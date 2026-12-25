// M17 independently verified executable Rust decision primitives.
// All executable bodies used by the actual research NBE worker.
use vstd::prelude::*;
verus! {
pub const DENY: u8 = 0;
pub const STOCK: u8 = 1;
pub const TARGET_ABSENT: u8 = 2;
pub const OPTIONAL_ABSENT: u8 = 3;
pub fn load_choice(name:u32,target:u32,stock:bool,probe:Option<u32>) -> (r:u8)
    ensures
      (r == TARGET_ABSENT) <==> name == target,
      (r == STOCK) <==> name != target && stock,
      (r == OPTIONAL_ABSENT) <==> name != target && !stock && probe == Some(name) && name >= 0x80000000u32,
      (r == DENY) <==> name != target && !stock && !(probe == Some(name) && name >= 0x80000000u32),
{
    if name == target { return TARGET_ABSENT; }
    if stock { return STOCK; }
    if probe == Some(name) && name >= 0x80000000u32 { return OPTIONAL_ABSENT; }
    DENY
}
pub fn value_choice(loaded:bool,has_value:bool)->(r:bool)
    ensures r <==> loaded && has_value
{ loaded && has_value }
pub fn missing_denied(name:u32,target:u32)->(r:bool)
    ensures r <==> name != target
{ name != target }
pub fn registration_choice(worker_ok:bool,denied:bool,native:bool,target_fresh:bool)->(r:bool)
    ensures r <==> worker_ok && !denied && !native && target_fresh
{ worker_ok && !denied && !native && target_fresh }
pub fn sticky_failure(previous:bool,failure:bool)->(r:bool)
    ensures r <==> previous || failure
{ previous || failure }
// Exact cache index from pinned nbe/mod.rs.
pub fn decl_cache_slot(n:u32)->(r:usize)
    ensures r < 4096,
{
    let h=n.wrapping_mul(0x9e37_79b9u32);
    assert((h >> 20u32) < 4096u32) by(bit_vector);
    (h >> 20u32) as usize
}
// A hash collision is not a cache match. Never permit an absent record.
pub fn decl_cache_hit(request:u32,cached:u32,present:bool)->(r:bool)
    ensures r <==> request == cached && present
{ request == cached && present }
// Slot selection for actual append-only block and OnceCell allocator.
// Return (0,0) on invalid/exhausted state instead of wrapping. The caller
// still owns the safe Rust reference/OnceCell operations.
pub fn arena_choice(used:usize,capacity:usize)->(r:(u8,usize))
    ensures
       (r.0 == 1) <==> used < capacity,
       r.0 == 1 ==> r.1 == used && r.1 < capacity && r.1 + 1 <= capacity,
       (r.0 == 2) <==> used == capacity && capacity > 0 && capacity <= usize::MAX / 2,
       r.0 == 2 ==> r.1 == 2 * capacity && r.1 > capacity,
       (r.0 == 0) <==> used >= capacity && !(used == capacity && capacity > 0 && capacity <= usize::MAX / 2),
{
    if used < capacity { return (1,used); }
    if used == capacity && capacity > 0 && capacity <= usize::MAX / 2 {
        return (2,capacity*2);
    }
    (0,0)
}
// M18 exact memo match and success-only canonical key.
pub fn eval_closed_hit(request_expr:u32,request_sub:u32,cached_expr:u32,cached_sub:u32)->(r:bool)
    requires request_expr < 0xfffffffdu32
    ensures r <==> request_expr != 0xffffffffu32 && request_expr == cached_expr && request_sub == cached_sub
{ request_expr != 0xffffffffu32 && request_expr == cached_expr && request_sub == cached_sub }
pub fn eval_open_hit(request_expr:u32,request_env:u32,request_sub:u32,cached_expr:u32,cached_env:u32,cached_sub:u32)->(r:bool)
    requires request_expr < 0xfffffffdu32
    ensures r <==> request_expr != 0xffffffffu32 && request_expr == cached_expr && request_env == cached_env && request_sub == cached_sub
{ request_expr != 0xffffffffu32 && request_expr == cached_expr && request_env == cached_env && request_sub == cached_sub }
pub fn inst_hit(request_closure:u32,request_arg:u32,cached_closure:u32,cached_arg:u32)->(r:bool)
    requires request_closure < 0xfffffffdu32
    ensures r <==> request_closure != 0xffffffffu32 && request_closure == cached_closure && request_arg == cached_arg
{ request_closure != 0xffffffffu32 && request_closure == cached_closure && request_arg == cached_arg }
pub fn deq_pair(a:u32,b:u32)->(r:(u32,u32))
    ensures (r.0 == a && r.1 == b) || (r.0 == b && r.1 == a), r.0 <= r.1
{ if a<=b {(a,b)} else {(b,a)} }

}



