use std::{env,fs,path::Path};

fn function(src: &str, marker: &str) -> String {
    let start=src.find(marker).unwrap_or_else(||panic!("missing {marker}"));
    let brace=start+src[start..].find('{').expect("body");
    let mut depth=0usize;
    for (off,ch) in src[brace..].char_indices() {
        match ch { '{'=>depth+=1,'}'=>{depth-=1;if depth==0{return src[start..brace+off+1].to_string()}},_=>{} }
    }
    panic!("unterminated {marker}")
}
fn compact(s:&str)->String{s.chars().filter(|c|!c.is_whitespace()).collect()}
fn ordered(src:&str, pieces:&[&str]) {
    let s=compact(src);let mut at=0;
    for part in pieces {
        let q=compact(part);
        let off=s[at..].find(&q).unwrap_or_else(||panic!("missing ordered source fragment: {part}"));
        at+=off+q.len();
    }
}
fn fnv(s:&str)->u64{s.as_bytes().iter().fold(0xcbf29ce484222325u64,|h,b|(h^u64::from(*b)).wrapping_mul(0x100000001b3))}
fn main(){
let repo=env::args().nth(1).expect("pinned checkout");
let p=Path::new(&repo).join("engines");
let conv=fs::read_to_string(p.join("slean-kernel/src/nbe/conv.rs")).unwrap();
let whnf=fs::read_to_string(p.join("slean-kernel/src/nbe/whnf.rs")).unwrap();
let rules=fs::read_to_string(p.join("slean-kernel/src/nbe/rules.rs")).unwrap();
let builtins=fs::read_to_string(p.join("slean-kernel/src/builtins.rs")).unwrap();
let num=fs::read_to_string(p.join("slean-base/src/number.rs")).unwrap();
let mag=fs::read_to_string(p.join("slean-base/src/mag.rs")).unwrap();
let checks: Vec<(&str,&str,&str,Vec<&str>)>=vec![
("unfold_with",&whnf,"pub(super) fn unfold_with(",vec!["self.memo(v).unfold","if m == NO_UNFOLD","return Ok(None)","if !m.is_none()","return Ok(Some(m))","self.unfold_miss(v, known)?","self.memo_mut(v).unfold = r.unwrap_or(NO_UNFOLD)"]),
("unfold_miss",&whnf,"fn unfold_miss(",vec!["self.const_head(v)","match known","self.delta_info(v)","ConstantInfo::Thm(t) => self.theorem_value","d.value().expect","self.def_value(c, v)?","self.delta.get(&(c, ls))","self.mk_sub(c, &d.cval().level_params, ls)?","self.eval(value, EnvId::EMPTY, sub)?","self.delta.insert((c, ls), f)","let args = self.args(v)","self.mk_apps(f, &args)"]),
("unfold_whnf_core",&conv,"fn unfold_whnf_core(",vec!["self.unfold_with(v, Some(d))?","self.whnf_core_cheap(u)"]),
("lazy_delta_step",&conv,"fn lazy_delta_step_in(",vec!["self.side_delta(&mut sides.left, *t_n)","self.side_delta(&mut sides.right, *s_n)","(None, None) => return Ok(Status::Unknown)","self.unfold_proj_app(*s_n)?","*s_n = s2","*t_n = self.unfold_whnf_core(*t_n, dt)?","self.unfold_proj_app(*t_n)?","*t_n = t2","*s_n = self.unfold_whnf_core(*s_n, ds)?","compare_hints(ht, hs)","self.equal_by_arguments(*t_n, *s_n)?","return Ok(Status::Equal)","*t_n = self.unfold_whnf_core(*t_n, dt)?","*s_n = self.unfold_whnf_core(*s_n, ds)?","self.quick(*t_n, *s_n)?","Some(true) => Status::Equal","Some(false) => Status::Diff","None => Status::Continue"]),
("equal_by_arguments",&conv,"fn equal_by_arguments(",vec!["self.const_head(t), self.const_head(s)","kt == 0 || ks == 0 || ct != cs","return Ok(false)","self.deq_fail.contains_key(&key)","return Ok(false)","self.levels_equiv(lt, ls) && self.def_eq_args(t, s)?","return Ok(true)"]),
("lazy_delta",&conv,"fn lazy_delta(&mut",vec!["self.def_eq_offset(*t_n, *s_n)?","if self.eager || (!self.open(*t_n) && !self.open(*s_n))","self.reduce_nat(*t_n)?","self.def_eq_core(tv, *s_n)?","self.reduce_nat(*s_n)?","self.def_eq_core(*t_n, sv)?","self.reduce_native(*t_n)?","self.reduce_native(*s_n)?","self.lazy_delta_step(t_n, s_n, &mut sides)?","Status::Continue","Status::Unknown","Status::Equal","Status::Diff"]),
("lazy_delta_proj",&conv,"fn lazy_delta_proj(",vec!["self.lazy_delta_step(&mut t_n, &mut s_n, &mut sides)?","Status::Equal => return Ok(true)","Status::Unknown | Status::Diff","self.reduce_proj_core(sname, idx, t_n)?","self.reduce_proj_core(sname, idx, s_n)?","self.def_eq_core(t, s)","self.def_eq_core(t_n, s_n)"]),
("nat_op",&whnf,"pub(super) fn nat_op(",vec!["n.nat_add","n.nat_sub","n.nat_mul","n.nat_pow","n.nat_gcd","n.nat_mod","n.nat_div","n.nat_beq","n.nat_ble","n.nat_land","n.nat_lor","n.nat_xor","n.nat_shift_left","n.nat_shift_right","ops.iter().position"]),
("reduce_nat",&whnf,"pub(super) fn reduce_nat(",vec!["if self.is_succ(v)","self.whnf(self.arg(v, 0))?","return self.succ_of(a)","self.reduce_nat_op(v)"]),
("reduce_nat_op",&whnf,"fn reduce_nat_op(",vec!["n.tag != Tag::App || n.c != 2","on.tag != Tag::Const || on.b != LevelsId::EMPTY.0","self.nat_op(NameId(on.a))","self.builtins().nat_op(usize::from(which))","self.whnf(self.arg(v, 0))?","self.is_nat_lit_ext(a1)","self.whnf(self.arg(v, 1))?","self.is_nat_lit_ext(a2)","self.nat_ref(a1), self.nat_ref(a2)","0 => sized(x + y)?","1 => sized(x - y)?","2 => sized(x * y)?","self.count_arg(y, \"Nat.pow\")?","x.pow(k)","4 => x.gcd(y)","5 => x % y","6 => x / y","7 => return Ok(Some(truth(x == y)))","8 => return Ok(Some(truth(x <= y)))","Ok(Some(self.mk_nat(r)))"]),
("reduce_native",&rules,"pub(super) fn reduce_native(",vec!["n.tag != Tag::App || n.c != 1","f.tag != Tag::Const || f.b != LevelsId::EMPTY.0","self.names.lean_reduce_bool","self.names.lean_reduce_nat","arg.tag != Tag::Const","let Some(loading) = self.loading","return decline(","loading.loader().eval_native"]),
("builtin_of",&builtins,"pub fn of<T: Terms>(",vec!["let typed = |c: NameId","get(c).is_some_and(|x| x.cval().level_params.is_empty() && ty(x.cval().ty))","let mut ops = 0u16","if nat_ok","for (i, op) in nat_ops(n).into_iter().enumerate()","if typed(op","is_arrow(t, &is_nat","ops |= 1 << i"]),
("number_plus",&num,"fn plus(",vec!["Word(a), Word(b)","a.checked_add(*b)","return Natural(Word(n))","Self::from_limbs(mag::add_mag(self.limbs(), b.limbs()))"]),
("number_minus",&num,"fn minus(",vec!["Word(a), Word(b)","a.saturating_sub(*b)","_ if *self <= *b => Self::ZERO","mag::sub_mag"]),
("number_times",&num,"fn times(",vec!["Word(a), Word(b)","a.checked_mul(*b)","return Natural(Word(n))","mag::mul_mag"]),
("number_pow",&num,"pub fn pow(",vec!["Word(a), Ok(e)","u32::try_from(e)","a.checked_pow(e)","return Natural(Word(n))","mag::pow_mag"]),
("number_div_rem",&num,"pub fn div_rem(",vec!["(_, Word(0)) => (Self::ZERO, self.clone())","(Word(a), Word(b)) => (Natural(Word(a / b)), Natural(Word(a % b)))","mag::divrem_mag"]),
("number_from_limbs",&num,"pub fn from_limbs(",vec!["mag::trim(&mut limbs)","[] => Self::ZERO","[n] => Natural(Word(n))","Natural(Long(limbs))"]),
("mag_trim",&mag,"pub fn trim(",vec!["while v.last() == Some(&0)","v.pop()"]),
("mag_add",&mag,"pub fn add_mag(",vec!["a.len().max(b.len()) + 1","add_mag_into(a, b, &mut r)","r.truncate(n)"]),
("mag_add_into",&mag,"pub fn add_mag_into(",vec!["a.len() >= b.len()","let n = a.len()","if sum(&mut out[..n], a, b)","out[n] = 1","return n + 1"]),
("mag_sum",&mag,"fn sum(",vec!["r.split_at_mut(b.len())","a.split_at(b.len())","let mut carry = false","r_low.iter_mut().zip(a_low).zip(b)","a.carrying_add(b, carry)","r_high.iter_mut().zip(a_high)","a.overflowing_add(u64::from(carry))","carry"])
];
for (name,src,marker,pieces) in checks {
 let f=function(src,marker);ordered(&f,&pieces);
 println!("{name} fnv1a={:016x}",fnv(&f));
 fs::write(format!("{name}.pinned.rs.txt"),f).unwrap();
}
}