import AdS5CFT4.SUSY.SchurSugawaraDictionary
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Cochain
/-! The classical low-degree BRST/Koszul ingredients for the Schur
gauging, using the literal traceless matrix Lie algebra and its adjoint
module. Mathlib's low Lie-cochain differential is reused, not redefined.
The gauge moment map is the genuine commutator of the two bosonic
matrices. Selected ghost-degree-one closures and the degree-one/two
Koszul composition are proved; this is not quantum VOA BRST nilpotency. -/
noncomputable section
namespace AdS5CFT4.SUSY.Schur
open Finset Matrix LieModule.Cohomology
abbrev Sl(N:ℕ):=LieAlgebra.SpecialLinear.sl (Fin N) ℂ
def d01 {N:ℕ}(q:Sl N):oneCochain ℂ (Sl N) (Sl N) where
 toFun x:=⁅x,q⁆
 map_add' x y:=by simp [add_lie]
 map_smul' r x:=by simp [smul_lie]
theorem ce_zero_one_two {N:ℕ}(q:Sl N):
 d₁₂ ℂ (Sl N) (Sl N) (d01 q)=0:=by
  apply Subtype.ext
  apply LinearMap.ext;intro x
  apply LinearMap.ext;intro y
  change ⁅x,⁅y,q⁆⁆-⁅y,⁅x,q⁆⁆-⁅⁅x,y⁆,q⁆=0
  rw [leibniz_lie x y q]
  abel
theorem ce_one_two_three {N:ℕ}(g:oneCochain ℂ (Sl N) (Sl N)):
 d₂₃ ℂ (Sl N) (Sl N) (d₁₂ ℂ (Sl N) (Sl N) g)=0:=by
  have H:=LinearMap.congr_fun (d₂₃_comp_d₁₂ ℂ (Sl N) (Sl N)) g
  simpa using H
def moment {N:ℕ}(q r:Sl N):Sl N:=⁅q,r⁆
theorem equivariant_moment {N:ℕ}(q r x:Sl N):
 d01 (moment q r) x=⁅d01 q x,r⁆+⁅q,d01 r x⁆:=by
  exact leibniz_lie x q r
abbrev Mat(N:ℕ):=Matrix (Fin N) (Fin N) ℂ
def mu {N:ℕ}(q r:Mat N):Mat N:=q*r-r*q
theorem actual_mu {N:ℕ}(q r:Sl N):((moment q r:Sl N):Mat N)=mu q.val r.val:=rfl
theorem trace_gauge_bilinear {N:ℕ}(x q r:Mat N):
 trace ((x*q-q*x)*r+q*(x*r-r*x))=0:=by
  have H:(x*q-q*x)*r+q*(x*r-r*x)=x*(q*r)-(q*r)*x:=by noncomm_ring
  rw [H,trace_sub,trace_mul_comm,sub_self]
theorem actual_moment_cycles {N:ℕ}(q r:Mat N):
 trace (q*mu q r)=0 ∧ trace (r*mu q r)=0:=by
  unfold mu;rw [mul_sub,mul_sub,trace_sub,trace_sub]
  constructor
  · have H:trace (q*(q*r))=trace (q*(r*q)):=by
      rw [trace_mul_comm q (q*r),mul_assoc]
    rw [H,sub_self]
  · have H:trace (r*(q*r))=trace (r*(r*q)):=by
      rw [trace_mul_comm r (r*q),mul_assoc]
    rw [H,sub_self]
/-- First Koszul pairing on actual moment-map matrix entries. The
redundant trace coordinate is allowed; no regular-sequence assertion. -/
abbrev IX(N:ℕ):=Fin N×Fin N
def K1 {N:ℕ}(q r:Mat N)(w:IX N→ℂ):ℂ:=∑i,w i*mu q r i.1 i.2
def K2 {N:ℕ}(q r:Mat N)(i j:IX N)(k:IX N):ℂ:=
 mu q r i.1 i.2*(if k=j then 1 else 0)-mu q r j.1 j.2*(if k=i then 1 else 0)
theorem koszul_two_one_zero {N:ℕ}(q r:Mat N)(i j:IX N):
 K1 q r (K2 q r i j)=0:=by
  unfold K1 K2;simp_rw [sub_mul,mul_assoc]
  rw [sum_sub_distrib]
  have E(a z:IX N):(∑k:IX N,mu q r a.1 a.2*((if k=z then (1:ℂ) else 0)*mu q r k.1 k.2))=
    mu q r a.1 a.2*mu q r z.1 z.2:=by
    rw [←mul_sum];simp
  rw [E,E];ring
def coeffTrace {N:ℕ}(X:Mat N)(i:IX N):ℂ:=X i.2 i.1
theorem koszul_trace {N:ℕ}(q r X:Mat N):
 K1 q r (coeffTrace X)=trace (X*mu q r):=by
  unfold K1 coeffTrace Matrix.trace
  rw [Fintype.sum_prod_type]
  simp_rw [Matrix.diag_apply,Matrix.mul_apply]
  rw [Finset.sum_comm]
theorem selected_supercurrent_closure {N:ℕ}(q r:Mat N):
 K1 q r (coeffTrace q)=0 ∧ K1 q r (coeffTrace r)=0:=by
  simp_rw [koszul_trace];exact actual_moment_cycles q r
#print axioms ce_zero_one_two
#print axioms ce_one_two_three
#print axioms equivariant_moment
#print axioms koszul_two_one_zero
#print axioms selected_supercurrent_closure
end AdS5CFT4.SUSY.Schur
