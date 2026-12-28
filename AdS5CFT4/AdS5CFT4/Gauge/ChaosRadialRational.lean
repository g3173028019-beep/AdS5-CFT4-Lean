import AdS5CFT4.Gauge.ChaosStarMaster
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Analysis.Analytic.Constructions
/-! # Exact divided differences for the resolved gravitational matrix
A rational radial coefficient has parameter-holomorphic values in C([0,1])
whenever its actual denominators stay nonzero. Its anchored first divided
difference is another rational expression with *only* those denominators:
no fictitious 1/x appears at a physical endpoint. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Rad
open Complex Set Filter
open AdS5CFT4.Gauge.BulkSound
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open scoped ContDiff
abbrev Param := ℂ × ℂ
inductive R where | k (z:ℂ) | e | r | u | plus (x y:R) | neg (x:R) | times (x y:R) | iv (x:R)
namespace R
instance (n:ℕ):OfNat R n:=⟨k n⟩
instance:Add R:=⟨plus⟩
instance:Neg R:=⟨neg⟩
instance:Sub R:=⟨fun a b=>a+ -b⟩
instance:Mul R:=⟨times⟩
instance:Div R:=⟨fun a b=>a*iv b⟩
def eval (p:Param) (u:ℂ):R→ℂ
  | .k a => a
  | .e => p.1
  | .r => p.2
  | .u => u
  | .plus a b => eval p u a+eval p u b
  | .neg a => -eval p u a
  | .times a b => eval p u a*eval p u b
  | .iv a => (eval p u a)⁻¹
def Safe (p:Param) (u:ℂ):R→Prop
  | .k _ | .e | .r | .u => True
  | .plus a b | .times a b => Safe p u a ∧ Safe p u b
  | .neg a => Safe p u a
  | .iv a => Safe p u a ∧ eval p u a≠0
@[simp] theorem eval_add (p t a b):eval p t (a+b)=eval p t a+eval p t b:=rfl
@[simp] theorem eval_mul (p t a b):eval p t (a*b)=eval p t a*eval p t b:=rfl
@[simp] theorem eval_neg (p t a):eval p t (-a)= -eval p t a:=rfl
@[simp] theorem eval_nat (p t) (n:ℕ):eval p t (OfNat.ofNat n)=n:=rfl
@[simp] theorem safe_nat (p t) (n:ℕ):Safe p t (OfNat.ofNat n):=trivial
@[simp] theorem safe_add (p t a b):Safe p t (a+b) ↔ Safe p t a ∧ Safe p t b:=Iff.rfl
@[simp] theorem safe_mul (p t a b):Safe p t (a*b) ↔ Safe p t a ∧ Safe p t b:=Iff.rfl
@[simp] theorem safe_neg (p t a):Safe p t (-a) ↔ Safe p t a:=Iff.rfl
@[simp] theorem eval_sub (p t a b):eval p t (a-b)=eval p t a-eval p t b:=rfl
@[simp] theorem eval_div (p t a b):eval p t (a/b)=eval p t a/eval p t b:=by change _*(eval p t b)⁻¹=_;rw [div_eq_mul_inv]
@[simp] theorem safe_sub (p t a b):Safe p t (a-b) ↔ Safe p t a ∧ Safe p t b:=Iff.rfl
@[simp] theorem safe_div (p t a b):Safe p t (a/b) ↔ Safe p t a ∧ Safe p t b ∧ eval p t b≠0:=Iff.rfl
def atU (v:ℂ):R→R
  | .k a => .k a
  | .e => .e
  | .r => .r
  | .u => .k v
  | .plus a b => atU v a+atU v b
  | .neg a => -atU v a
  | .times a b => atU v a*atU v b
  | .iv a => .iv (atU v a)
def dd (v:ℂ):R→R
  | .k _ | .e | .r => 0
  | .u => 1
  | .plus a b =>dd v a+dd v b
  | .neg a => -dd v a
  | .times a b =>dd v a*b+atU v a*dd v b
  | .iv a=> -(dd v a*iv a*iv (atU v a))
theorem atU_val (f:R) (p:Param) (t v:ℂ):eval p t (atU v f)=eval p v f:=by induction f <;>simp_all [atU,eval]
theorem atU_safe (f:R) (p:Param) (t v:ℂ):Safe p t (atU v f) ↔ Safe p v f:=by
  induction f <;>simp_all [atU,Safe,atU_val]
theorem dd_safe (f:R) (p:Param) (t v:ℂ) (h:Safe p t f) (k:Safe p v f):Safe p t (dd v f):=by
  induction f <;>simp_all [dd,atU_safe,atU_val,Safe]
theorem dd_val (f:R) (p:Param) (t v:ℂ) (h:Safe p t f) (k:Safe p v f):
  eval p t f-eval p v f=(t-v)*eval p t (dd v f):=by
  induction f with
  | k|e|r|u=>simp [eval,dd]
  | plus a b A B=>change _+_-(_+_)=(t-v)*(_+_);linear_combination A h.1 k.1+B h.2 k.2
  | neg a A=>change -_ - -_=(t-v)*(-_);linear_combination -A h k
  | times a b A B=>
    change _*_ - _*_=(t-v)*(eval p t (dd v a)*eval p t b+eval p t (atU v a)*eval p t (dd v b))
    rw [atU_val];linear_combination eval p t b*A h.1 k.1+eval p v a*B h.2 k.2
  | iv a A=>
    change (eval p t a)⁻¹-(eval p v a)⁻¹=(t-v)*(-(eval p t (dd v a)*(eval p t a)⁻¹*(eval p t (atU v a))⁻¹))
    rw [atU_val];field_simp [h.2,k.2];linear_combination -A h.1 k.1
def constS (a:ℂ):S:=ContinuousMap.const _ a
def lift (t:S) (p:Param):R→S
  | .k a =>constS a
  | .e =>constS p.1
  | .r =>constS p.2
  | .u =>t
  | .plus a b=>lift t p a+lift t p b
  | .neg a=> -lift t p a
  | .times a b=>lift t p a*lift t p b
  | .iv a=>Ring.inverse (lift t p a)
theorem eval_lift (f:R) (U:S) (p:Param) (h:∀x,Safe p (U x) f) (x:Seg):lift U p f x=eval p (U x) f:=by
  induction f generalizing x with
  | k|e|r|u=>rfl
  | plus a b A B=>exact congrArg₂ (·+·) (A (fun i=>(h i).1) x) (B (fun i=>(h i).2) x)
  | neg a A=>exact congrArg Neg.neg (A h x)
  | times a b A B=>exact congrArg₂ (·*·) (A (fun i=>(h i).1) x) (B (fun i=>(h i).2) x)
  | iv a A=>
    have N(i):lift U p a i≠0:=by rw [A (fun j=>(h j).1) i];exact (h i).2
    have iu:IsUnit (lift U p a):=(ContinuousMap.isUnit_iff_forall_ne_zero _).2 N
    have e:=congrArg (fun F:S=>F x) (Ring.inverse_mul_cancel _ iu)
    change Ring.inverse (lift U p a) x*lift U p a x=1 at e
    change Ring.inverse (lift U p a) x=(eval p (U x) a)⁻¹
    rw [←A (fun i=>(h i).1) x];exact (eq_inv_of_mul_eq_one_left e)
theorem holo (f:R) (U:S) (p:Param) (h:∀x,Safe p (U x) f):ContDiffAt ℂ ω (fun z=>lift U z f) p:=by
  induction f with
  | k|u=>exact contDiffAt_const
  | e=>exact (ContinuousLinearMap.const ℂ Seg).contDiff.contDiffAt.comp p contDiffAt_fst
  | r=>exact (ContinuousLinearMap.const ℂ Seg).contDiff.contDiffAt.comp p contDiffAt_snd
  | plus a b A B=>exact (A (fun i=>(h i).1)).add (B (fun i=>(h i).2))
  | neg a A=>exact (A h).neg
  | times a b A B=>exact (A (fun i=>(h i).1)).mul (B (fun i=>(h i).2))
  | iv a A=>
    have iu:IsUnit (lift U p a):=(ContinuousMap.isUnit_iff_forall_ne_zero _).2 (fun i=>by rw [eval_lift _ _ _ (fun x=>(h x).1)];exact (h i).2)
    have v:ContDiffAt ℂ ω (@Ring.inverse S _) (↑iu.unit:S):=(analyticAt_inverse (A:=S) (𝕜:=ℂ) iu.unit).contDiffAt
    rw [iu.unit_spec] at v;exact v.comp p (A (fun i=>(h i).1))
#print axioms dd_val
#print axioms holo
end R
end AdS5CFT4.Gauge.Chaos.Rad
