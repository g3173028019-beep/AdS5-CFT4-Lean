import AdS5CFT4.Protected.ProjectiveScale
import AdS5CFT4.Protected.FourSchwingerD

/-! # Real three-parameter projective D-representation
Eliminating the genuine overall scale leaves a positive homogeneous polynomial
Q with the six pair-distance coefficients. The auxiliary factor T cancels
exactly against the scale Gamma integral. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four
open Real MeasureTheory Set Filter

def projectiveQ (a b c e:E4) (u:Shape) := pairsQ (coords 1 u) a b c e
def projectiveDensity (d:ℝ) (a b c e:E4) (u:Shape) :=
  lengths d (coords 1 u)*(projectiveQ a b c e u)^(-2*d)

private theorem t1pos {u:Shape} (hu:u∈cone) : 0<T (coords 1 u) := by
  exact T_pos ⟨zero_lt_one,hu.1,hu.2.1,hu.2.2⟩

theorem projectiveQ_pos {a b c e:E4} (h : separated a b c e) {u:Shape} (hu:u∈cone) :
    0<projectiveQ a b c e u := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := h
  have H := dist_pos.mpr ab
  have H1:0<u.1:=hu.1
  have H2:0<u.2.1:=hu.2.1
  have H3:0<u.2.2:=hu.2.2
  unfold projectiveQ pairsQ coords;dsimp;positivity

lemma scale_point {d r:ℝ} (hr : 0<r) {u:Shape} (hu : u∈cone) (a b c e:E4) :
    pull (schwinger d a b c e) r u=lengths d (coords 1 u)*(T (coords 1 u))^(-2*d)*
    aux (2*d) (projectiveQ a b c e u/T (coords 1 u)) r := by
  let V:=T (coords 1 u)
  have hV : 0<V:=t1pos hu
  have hT : T (coords r (r • u))=r*V := by unfold T V coords;change r+r*u.1+r*u.2.1+r*u.2.2=r*(1+u.1+u.2.1+u.2.2);ring
  have hQ : pairsQ (coords r (r • u)) a b c e=r^2*projectiveQ a b c e u := by
    unfold pairsQ projectiveQ coords;change
      r*(r*u.1)*_+r*(r*u.2.1)*_+r*(r*u.2.2)*_+(r*u.1)*(r*u.2.1)*_+
      (r*u.1)*(r*u.2.2)*_+(r*u.2.1)*(r*u.2.2)*_=r^2*pairsQ ((1,u.1),u.2) a b c e
    unfold pairsQ;dsimp;ring
  have hL : lengths d (coords r (r • u))=r^(4*(d-1))*lengths d (coords 1 u) := by
    unfold lengths coords
    change r^(d-1)*(r*u.1)^(d-1)*(r*u.2.1)^(d-1)*(r*u.2.2)^(d-1)=
      r^(4*(d-1))*(1^(d-1)*u.1^(d-1)*u.2.1^(d-1)*u.2.2^(d-1))
    rw [mul_rpow hr.le (le_of_lt hu.1),mul_rpow hr.le (le_of_lt hu.2.1),mul_rpow hr.le (le_of_lt hu.2.2),
      show 4*(d-1)=(d-1)*4 by ring,rpow_mul hr.le, rpow_ofNat,one_rpow];ring
  have hpow : r^3*r^(4*(d-1))*r^(-2*d)=r^(2*d-1) := by
    rw [←rpow_natCast,←rpow_add hr,←rpow_add hr];congr 1;norm_num;ring
  have he : -(r^2*projectiveQ a b c e u/(r*V)) = -((projectiveQ a b c e u/V)*r) := by field_simp [hr.ne',hV.ne'] <;> ring
  rw [pull,schwinger,hL,hT,hQ,he,mul_rpow hr.le hV.le,aux,←hpow];ring

theorem integrated_scale {d : ℝ} (hd : 1<d) {a b c e:E4} (h : separated a b c e) {u:Shape} (hu:u∈cone) :
    (∫ r, pull (schwinger d a b c e) r u ∂rayMeasure)=Gamma (2*d)*projectiveDensity d a b c e u := by
  have T0:=t1pos hu
  have Q0:=projectiveQ_pos h hu
  have eQ := aux_int (show 0<2*d by linarith) (div_pos Q0 T0)
  have eq : (fun r => pull (schwinger d a b c e) r u) =ᵐ[rayMeasure] fun r=>lengths d (coords 1 u)*
    (T (coords 1 u))^(-2*d)*aux (2*d) (projectiveQ a b c e u/T (coords 1 u)) r :=
    (ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))).mono fun _ hr=>scale_point hr hu a b c e
  rw [integral_congr_ae eq,integral_const_mul,eQ,div_rpow Q0.le T0.le,projectiveDensity]
  have n := (rpow_pos_of_pos T0 (-2*d)).ne'
  field_simp [n] <;> ring

theorem projective_four {d : ℝ} (hd : 1<d) {a b c e:E4} (h : separated a b c e) :
    D d a b c e=π^2*Gamma (2*d-2)*Gamma (2*d)/(2*Gamma d^4)*
      (∫ u,projectiveDensity d a b c e u ∂triples) := by
  rw [true_four_parameter hd h,projective_swap (by unfold schwinger lengths T pairsQ;fun_prop) (schwinger_integrable hd h),
    integral_congr_ae (cone_ae.mono (fun u hu => integrated_scale hd h hu)),integral_const_mul];ring

theorem projective_integrable {d : ℝ} (hd : 1<d) {a b c e:E4} (h : separated a b c e) :
    Integrable (projectiveDensity d a b c e) triples := by
  apply Integrable.of_integral_ne_zero;intro hh
  have H := projective_four hd h
  rw [hh,mul_zero] at H;exact (four_pos hd h).ne' H

end AdS5CFT4.Protected.Witten.Contact.Four
#print axioms AdS5CFT4.Protected.Witten.Contact.Four.projective_four
