import AdS4CFT3.RoundThreeFrame
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
/-! # One SU(2) BPST instanton from its genuine gauge connection
Regular gauge, Euclidean orientation 0123. The color basis uses
[tₐ,t_b]=ε_abc t_c and −tr(tₐt_b)=δ_ab/2. Derivatives below are the
actual directional derivatives on the affine space of coordinates.
Use only the generic archived ε convention (not any 4/3 physical claim). -/
open Real Finset Filter
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.BPSTConnection
open AdS4CFT3.OneLoop.Frame (eps)
abbrev X := Fin 4 → ℝ
def eta (a : Fin 3) (i j : Fin 4) : ℝ :=
  if j=3 then (if i.val=a.val then 1 else 0)
  else if i=3 then -(if j.val=a.val then 1 else 0)
  else eps a (Fin.ofNat 3 i.val) (Fin.ofNat 3 j.val)
def n2 (q : X) := ∑j,q j^2
def D (r : ℝ) (q : X) := n2 q+r^2
def ell (a : Fin 3) (i : Fin 4) (q : X) := ∑j,eta a i j*q j
def A (r : ℝ) (q : X) (a : Fin 3) (i : Fin 4) := 2*ell a i q/D r q
def shift (q : X) (k : Fin 4) (t : ℝ) (i : Fin 4) := q i+if i=k then t else 0
def coordD (k : Fin 4) (g : X→ℝ) (q : X) := deriv (fun t ↦g (shift q k t)) 0
def F (r : ℝ) (q : X) (a : Fin 3) (i j : Fin 4) :=
  coordD i (fun v ↦A r v a j) q-coordD j (fun v ↦A r v a i) q +
    ∑b : Fin 3,∑c : Fin 3,eps a b c*A r q b i*A r q c j
theorem dpos {r : ℝ} (h : 0<r) (q : X) : 0<D r q := by
  unfold D n2;exact add_pos_of_nonneg_of_pos (sum_nonneg fun j _ ↦sq_nonneg _) (sq_pos_of_pos h)
theorem skew (a : Fin 3) (i j : Fin 4) : eta a i j= -eta a j i := by
  fin_cases a <;>fin_cases i <;>fin_cases j <;>norm_num [eta,eps,Fin.ofNat]
theorem shift_D (r : ℝ) (q : X) (i : Fin 4) (t : ℝ) :
    D r (shift q i t)=D r q+2*q i*t+t^2 := by
  fin_cases i <;>simp [D,n2,shift,Fin.sum_univ_four] <;>ring
private theorem shift_ell (q : X) (i k : Fin 4) (a : Fin 3) (t : ℝ) :
    ell a i (shift q k t)=ell a i q+eta a i k*t := by
  fin_cases k <;>simp [ell,shift,Fin.sum_univ_four] <;>ring
theorem derivative {r : ℝ} (h : 0<r) (q : X) (a : Fin 3) (i k : Fin 4) :
    coordD k (fun v ↦A r v a i) q=2*eta a i k/D r q-4*ell a i q*q k/(D r q)^2 := by
  unfold coordD A;simp_rw [shift_D,shift_ell]
  have E:=(((((hasDerivAt_id' (0:ℝ)).const_mul (eta a i k)).const_add (ell a i q)).const_mul 2)).div
    ((((hasDerivAt_id' (0:ℝ)).const_mul (2*q k)).const_add (D r q)).add ((hasDerivAt_id' (0:ℝ)).pow 2)) (by simpa using (dpos h q).ne')
  apply HasDerivAt.deriv;apply E.congr_deriv;simp [Pi.add_apply,Pi.pow_apply];field_simp [(dpos h q).ne'] <;> ring
set_option maxHeartbeats 800000 in
private theorem bracket (q : X) (a : Fin 3) (i j : Fin 4) :
    (∑b : Fin 3,∑c : Fin 3,eps a b c*ell b i q*ell c j q)=
      eta a i j*n2 q+ell a j q*q i-ell a i q*q j := by
  fin_cases a <;>fin_cases i <;>fin_cases j <;>
    norm_num [ell,eta,eps,n2,Fin.sum_univ_three,Fin.sum_univ_four,Fin.ofNat] <;>ring
theorem curvature {r : ℝ} (h : 0<r) (q : X) (a : Fin 3) (i j : Fin 4) :
    F r q a i j=(-4*r^2/(D r q)^2)*eta a i j := by
  have B (b c : Fin 3) : eps a b c*A r q b i*A r q c j=(eps a b c*ell b i q*ell c j q)*(4/(D r q)^2) := by unfold A;ring
  rw [F,derivative h,derivative h,skew a j i]
  simp_rw [B,←Finset.sum_mul]
  rw [bracket];field_simp [(dpos h q).ne'];unfold D;ring
/-- In ordered 4d coordinates the three Hodge pairs 01↔23, 02↔31,
03↔12 fix every component by antisymmetry. -/
theorem selfdual {r : ℝ} (h : 0<r) (q : X) (a : Fin 3) :
    F r q a 0 1=F r q a 2 3 ∧ F r q a 0 2=F r q a 3 1 ∧ F r q a 0 3=F r q a 1 2 := by
  simp only [curvature h];fin_cases a <;>norm_num [eta,eps,Fin.ofNat]
def sumF2 (r : ℝ) (q : X) := ∑a : Fin 3,∑i : Fin 4,∑j : Fin 4,(F r q a i j)^2
theorem actual_density {r : ℝ} (h : 0<r) (q : X) : sumF2 r q=192*r^4/(D r q)^4 := by
  unfold sumF2;simp only [curvature h,mul_pow,← Finset.mul_sum]
  norm_num [Fin.sum_univ_three,Fin.sum_univ_four,eta,eps,Fin.ofNat];ring
#print axioms curvature
#print axioms selfdual
#print axioms actual_density
end AdS5CFT4.Localization.BPSTConnection


