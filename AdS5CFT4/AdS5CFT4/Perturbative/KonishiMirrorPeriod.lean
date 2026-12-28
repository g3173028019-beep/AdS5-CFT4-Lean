import AdS5CFT4.Perturbative.KonishiMirrorAlgebra
import AdS5CFT4.Perturbative.KonishiQuarticPeriods
import AdS5CFT4.Perturbative.KonishiRadialMoments

/-! # Integrating every mirror charge, including its exceptional first member

The physical real integral is evaluated rather than replaced by a
postulated residue table. At Q=1 the removable two poles are filled in
first; replacing those two values does not affect a Lebesgue integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Konishi
open Real Filter MeasureTheory
set_option linter.unusedSimpArgs false

def coreVal (q : ℝ) :=c1 q/(2*q)+c2 q/(4*q^3)+3*c3 q/(16*q^5)+5*c4 q/(32*q^7)
def pairVal (q h : ℝ) :=(u q+b q/(1/3+h^2))/(36*h)
def value (q : ℝ) :=(coreVal q+pairVal q (q+1)+pairVal (-q) (q-1))/scaleD q

theorem corePeriod {Q : ℝ} (H : 0<Q) : Period (fun q=>central Q (q^2)) (coreVal Q):=by
  obtain ⟨A,B,C,D⟩:=actual_moments H
  apply ((((A.scale (c1 Q)).add (B.scale (c2 Q))).add (C.scale (c3 Q))).add (D.scale (c4 Q))).congr
  · intro q;unfold moment central;ring
  · unfold coreVal;ring

theorem eachPeriod {Q : ℝ} (H : 1<Q) : Period (fun q=>raw Q (q^2)) (value Q):=by
  have P : 0<Q+1:=by linarith
  have M : 0<Q-1:=by linarith
  have C:=corePeriod (show 0<Q by linarith)
  have A:=quart_read P (u Q) (b Q)
  have B:=quart_read M (u (-Q)) (b (-Q))
  apply (((C.add A).add B).scale (scaleD Q)⁻¹).congr
  · intro q;rw [partial_fractions (show q^2+Q^2≠0 by positivity) (quart_pos P q).ne' (quart_pos M q).ne']
    unfold expansion linear peak quart;ring
  · unfold value pairVal;ring

theorem firstPeriod : Period (fun q=>oneRaw (q^2)) (value 1):=by
  have C:=corePeriod (Q:=1) (by norm_num)
  have A:=quart_read (h:=2) (by norm_num) (u 1) (b 1)
  apply ((C.add A).scale (scaleD 1)⁻¹).congr
  · intro q;rw [one_expansion (by positivity:q^2+1≠0) (quart_pos (h:=2) (by norm_num) q).ne']
    unfold linear peak quart;ring
  · norm_num [value,pairVal];ring

def kernel (n : ℕ) (q : ℝ) :=match n with
  | 0=>oneRaw (q^2)
  | k+1=>raw ((k:ℝ)+2) (q^2)
theorem mirror_integral (n : ℕ) :
    Integrable (kernel n) ∧ (∫q : ℝ,kernel n q)/(2*π)=value ((n:ℝ)+1):=by
  cases n with
  | zero=>
    change Integrable (fun q:ℝ=>oneRaw (q^2)) ∧ _
    simpa [kernel] using actual_integral firstPeriod (fun q=>by unfold oneRaw;exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_nonneg (by positivity) (quart_pos (h:=2) (by norm_num) q).le))
  | succ k=>
    let Q:ℝ:=k+2;have H : 1<Q:=by dsimp [Q]; linarith [Nat.cast_nonneg (α:=ℝ) k]
    have A:=actual_integral (eachPeriod H) (fun q=>by
      unfold raw;apply div_nonpos_of_nonpos_of_nonneg
      · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
      · exact mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (quart_pos (h:=Q-1) (by linarith) q).le) (quart_pos (h:=Q+1) (by linarith) q).le)
    change Integrable (fun q:ℝ=>raw Q (q^2)) ∧ _
    simpa [kernel,Q,add_assoc,show (1:ℝ)+1=2 by norm_num] using A

theorem first_ae : (fun q : ℝ=>raw 1 (q^2))=ᵐ[volume]kernel 0:=by
  let a:=Real.sqrt (1/3)
  have A : 3*a^2=1:=by dsimp [a];rw [sq_sqrt (by positivity)];norm_num
  filter_upwards [Measure.ae_ne volume a,Measure.ae_ne volume (-a)] with q H K
  apply one_cancel (by positivity) (quart_pos (h:=2) (by norm_num) q).ne'
  intro V;have E : (q-a)*(q+a)=0:=by nlinarith
  rcases mul_eq_zero.mp E with F|F;exact H (by linarith);exact K (by linarith)

end AdS5CFT4.Perturbative.Konishi
#print axioms AdS5CFT4.Perturbative.Konishi.mirror_integral
#print axioms AdS5CFT4.Perturbative.Konishi.first_ae
