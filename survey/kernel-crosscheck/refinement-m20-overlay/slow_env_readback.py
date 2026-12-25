from pathlib import Path
p=Path("engines/slean-kernel/src/nbe/mod.rs");s=p.read_text("utf-8-sig")
# Add independent tail-by-tail readback, deliberately ignoring optimized
# run/base/skip links and reading sparse rank by bit enumeration.
anchor="    fn env_get(&self, env: EnvId, i: u32) -> R<V> {"
assert s.count(anchor)==1
idx=s.index(anchor)
helper="""    // M20 independent exact environment readback, no run/base/skip links.
    fn research_env_get_slow(&self, mut env:EnvId, mut i:u32)->Option<V>{
        loop {
            let n=self.envs.get(env.0 as usize)?;
            if i>=n.len{return None}
            if !n.frame {
                if i==0{return Some(n.head)}
                i-=1;
            } else if n.sparse {
                let words=self.wide_sets.get(n.base.0 as usize)?;
                let bit=n.len-1-i;
                let test=|j:u32| words.get((j/64) as usize).is_some_and(|w|(*w>>(j%64))&1==1);
                if !test(bit){return Some(self.w.unread)}
                let rank=(0..bit).filter(|j|test(*j)).count();
                return self.frame_vals.get(n.head.0 as usize+rank).copied()
            } else {
                let own=n.own();
                if i<own {return self.frame_vals.get(n.head.0 as usize+i as usize).copied()}
                i-=own;
            }
            assert!(n.tail.0<env.0,"environment reference is not older");
            env=n.tail;
        }
    }
"""
# Anchor may carry inline attribute intended original env_get; insert helper
# before it (move attributes isn't semantically important).
s=s[:idx]+helper+s[idx:]
start=s.index(anchor);b=s.index("{",start);j=b+1;d=1
while d:d+=int(s[j]=="{")-int(s[j]=="}");j+=1
orig=s[b+1:j-1]
post="""
        })();
        let expected=self.research_env_get_slow(env,i);
        match (&checked,expected) {
            (Ok(actual),Some(expected)) => assert_eq!(*actual,expected,"fast environment readback mismatch"),
            (Err(_),None) => (),
            _=>panic!("fast environment readback status mismatch"),
        }
        research_readback(4);
        checked
    """
s=s[:b+1]+"\n        let checked=(||{"+orig+post+s[j-1:]
s=s.replace("RESEARCH_READBACK: [std::sync::atomic::AtomicUsize;4]","RESEARCH_READBACK: [std::sync::atomic::AtomicUsize;5]").replace("[const {std::sync::atomic::AtomicUsize::new(0)};4]","[const {std::sync::atomic::AtomicUsize::new(0)};5]").replace("pub fn research_readback_counts() -> [usize;4]","pub fn research_readback_counts() -> [usize;5]")
p.write_text(s,"utf8")

