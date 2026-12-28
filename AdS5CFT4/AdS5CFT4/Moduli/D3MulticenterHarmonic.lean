import AdS5CFT4.Moduli.D3Flux

/-! The multicentre warp of the actual D3 metric, with independent
charges and brane positions. Both mixed and diagonal second partials
are derivatives of the same summed harmonic function away from sources. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi
open Filter Set
open scoped Topology BigOperators
open AdS5CFT4.Moduli

def dr {K:ℕ} (P:Fin K→D3Transverse) (r:D3Transverse) (j:Fin K) := r-P j
def gd (C:ℝ) (w:D3Transverse) (i:Fin 6) := -4*C*w i/(transverseSq w)^3
def hd (C:ℝ) (w:D3Transverse) (i j:Fin 6) :=
  -4*C*(if i=j then 1 else 0)/(transverseSq w)^3+
  24*C*w i*w j/(transverseSq w)^4
def grad {K:ℕ} (P:Fin K→D3Transverse) (Q:Fin K→ℝ) (r:D3Transverse) (i:Fin 6) :=
  ∑a,gd (Q a) (dr P r a) i
def hess {K:ℕ} (P:Fin K→D3Transverse) (Q:Fin K→ℝ) (r:D3Transverse) (i j:Fin 6) :=
  ∑a,hd (Q a) (dr P r a) i j

theorem shift (r s:D3Transverse) (t:ℝ) (i:Fin 6) :
    (r+t • transverseAxis i)-s=(r-s)+t • transverseAxis i := by abel
theorem d_warp {K:ℕ} (h:ℝ) (P:Fin K→D3Transverse) (Q:Fin K→ℝ)
    (r:D3Transverse) (reg:∀a,r≠P a) (i:Fin 6) :
    HasDerivAt (fun t:ℝ↦multiWarp h P Q (r+t • transverseAxis i)) (grad P Q r i) 0 := by
  let term := fun a:Fin K↦fun t:ℝ↦radialH 0 (Q a) ((r-P a)+t • transverseAxis i)
  have d (a:Fin K):HasDerivAt (term a) (gd (Q a) (dr P r a) i) 0 := by
    simpa [term,gd,dr,dot_axis] using radialH_directional 0 (Q a) (sub_ne_zero.mpr (reg a)) (transverseAxis i)
  convert (HasDerivAt.fun_sum (u:=Finset.univ) (fun a _↦d a)).const_add h using 1
  funext t; simp only [multiWarp,term,radialH,zero_add,transverseSq_norm,←pow_mul,shift]; norm_num
  rfl

theorem d_grad {K:ℕ} (P:Fin K→D3Transverse) (Q:Fin K→ℝ)
    (r:D3Transverse) (reg:∀a,r≠P a) (i j:Fin 6) :
    HasDerivAt (fun t:ℝ↦grad P Q (r+t • transverseAxis j) i) (hess P Q r i j) 0 := by
  unfold grad hess
  apply HasDerivAt.fun_sum; intro a _
  have w:=sq_directional (r-P a) (transverseAxis j)
  rw [dot_axis] at w
  have co : HasDerivAt (fun t:ℝ↦((r-P a)+t • transverseAxis j) i) (if i=j then 1 else 0) 0 := by
    convert ((hasDerivAt_id (0:ℝ)).mul_const (transverseAxis j i)).const_add ((r-P a) i) using 1 <;>
      simp [transverseAxis,add_comm]
  have nz:transverseSq (r-P a)≠0 := (transverseSq_pos (sub_ne_zero.mpr (reg a))).ne'
  have d := (co.const_mul (-4*Q a)).div (w.pow 3) (by simpa using pow_ne_zero 3 nz)
  simp only [dr,gd,shift]; convert d using 1
  simp only [Pi.pow_apply,hd,dr,zero_smul,add_zero,PiLp.zero_apply,zero_mul,one_mul]
  field_simp; ring

theorem hess_symm {K:ℕ} (P:Fin K→D3Transverse) (Q:Fin K→ℝ) (r:D3Transverse) (i j:Fin 6) :
    hess P Q r i j=hess P Q r j i := by
  unfold hess; apply Finset.sum_congr rfl; intro a _; simp [hd,eq_comm]; ring

theorem zero_hess_trace {K:ℕ} (P:Fin K→D3Transverse) (Q:Fin K→ℝ) (r:D3Transverse) (reg:∀a,r≠P a) :
    ∑i,hess P Q r i i=0 := by
  rw [show (∑i,hess P Q r i i)=∑a,∑i,hd (Q a) (dr P r a) i i from Finset.sum_comm]
  apply Finset.sum_eq_zero; intro a _
  have nz:transverseSq (dr P r a)≠0 := (transverseSq_pos (sub_ne_zero.mpr (reg a))).ne'
  simp only [hd,ite_true,mul_one,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,←Finset.sum_div]
  have sqs: ∑i,24*Q a*(dr P r a i)*(dr P r a i)=24*Q a*transverseSq (dr P r a) := by
    simp only [transverseSq,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  rw [sqs]; field_simp; ring

#print axioms d_warp
#print axioms d_grad
#print axioms zero_hess_trace
end AdS5CFT4.Moduli.Multi
