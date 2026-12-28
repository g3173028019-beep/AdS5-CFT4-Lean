import AdS5CFT4.Localization.CurvatureAngleBound
import AdS5CFT4.Localization.MovingBarnesRiemann
/-! Actual right-cell integration control and telescopic error.
The previously checked reciprocal majorant is reused only as
real analysis, not as a Barnes/instanton physical input. -/
noncomputable section
open Real Filter Set Finset
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureAngle
open AdS5CFT4.Localization.MovingBarnes (reciprocal telescopic_major telescope)

lemma shape_cont_pos {r:ℝ}(R:0<r):ContinuousAt shape r:=
  (shape_deriv R.ne').continuousAt

theorem cell_error {r h:ℝ}(R:0≤r)(H:0<h):
    |h*shape (r+h)-(primitive (r+h)-primitive r)|≤320*h^2/(1+r)^2:=by
  have lt:r<r+h:=by linarith
  obtain ⟨c,hc,E⟩:=exists_hasDerivAt_eq_slope primitive shape lt primitive_cont.continuousOn
    (fun x X=>primitive_deriv (lt_of_le_of_lt R X.1).ne')
  have E':primitive (r+h)-primitive r=h*shape c:=by
    rw [show r+h-r=h by ring] at E
    exact ((eq_div_iff H.ne').mp E).symm.trans (mul_comm _ _)
  have Cp:0<c:=R.trans_lt hc.1
  have SC:ContinuousOn shape (Icc c (r+h)):=fun x X=>(shape_cont_pos (Cp.trans_le X.1)).continuousWithinAt
  obtain ⟨d,hd,F⟩:=exists_hasDerivAt_eq_slope shape slope hc.2 SC
    (fun x X=>shape_deriv (Cp.trans X.1).ne')
  have P:0<r+h-c:=sub_pos.mpr hc.2
  have F':shape (r+h)-shape c=(r+h-c)*slope d:=((eq_div_iff P.ne').mp F).symm.trans (mul_comm _ _)
  have D:r≤d:=le_of_lt (hc.1.trans hd.1)
  have B:|slope d|≤320/(1+r)^2:=(slope_bound (Cp.trans hd.1)).trans (by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    gcongr)
  rw [E',←mul_sub,F',abs_mul,abs_mul,abs_of_pos H,abs_of_pos P,←mul_assoc]
  calc
    _ ≤ h*(r+h-c)*(320/(1+r)^2):=mul_le_mul_of_nonneg_left B (by positivity)
    _ ≤ h*h*(320/(1+r)^2):=by gcongr;linarith [hc.1]
    _ =_:=by ring

lemma reciprocal_major(h:ℝ)(H:0<h)(j:ℕ):
    320*h^2/(1+h*j)^2≤320*h*(1+h)*(reciprocal h j-reciprocal h (j+1)):=by
  have B:=mul_le_mul_of_nonneg_left (telescopic_major h H j) (show 0≤(10/3:ℝ) by norm_num)
  convert B using 1 <;>ring

theorem finite_error(h:ℝ)(H:0<h)(m:ℕ):
    |(∑j∈range m,h*shape (h*(j+1)))-(primitive (h*m)-primitive 0)|≤
      320*h*(1+h)*(1-reciprocal h m):=by
  have F(j:ℕ):|h*shape (h*(j+1))-(primitive (h*(j+1))-primitive (h*j))|≤
      320*h*(1+h)*(reciprocal h j-reciprocal h (j+1)):=by
    rw [show h*((j:ℝ)+1)=h*j+h by ring]
    exact (cell_error (by positivity : 0≤h*j) H).trans (reciprocal_major h H j)
  calc
    _=|∑j∈range m,(h*shape (h*((j:ℝ)+1))-(primitive (h*((j:ℝ)+1))-primitive (h*j)))|:=by
      rw [sum_sub_distrib]
      have T:=telescope (fun j:ℕ=>primitive (h*j)) m
      push_cast at T
      simp only [mul_zero] at T
      rw [T]
    _≤∑j∈range m,|h*shape (h*((j:ℝ)+1))-(primitive (h*((j:ℝ)+1))-primitive (h*j))|:=abs_sum_le_sum_abs ..
    _≤∑j∈range m,320*h*(1+h)*(reciprocal h j-reciprocal h (j+1)):=sum_le_sum (fun j _=>F j)
    _=_:=by
      rw [←mul_sum]
      have T:=telescope (fun j=>-reciprocal h j) m
      have E(j:ℕ):reciprocal h j-reciprocal h (j+1)= -reciprocal h (j+1)- -reciprocal h j:=by ring
      apply congrArg (fun a:ℝ=>320*h*(1+h)*a)
      simp_rw [E,T]
      simp [reciprocal]
      ring

#print axioms cell_error
#print axioms finite_error
end AdS5CFT4.Localization.CurvatureAngle
