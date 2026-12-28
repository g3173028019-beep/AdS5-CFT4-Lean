import AdS5CFT4.Localization.MovingBarnesShape
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! Minimal unchanged pure analytic proof extraction from MassStrongRiemann; original source preserved. No rank-three or older ABJM source needed.
# Actual strong-coupling limit of the infinite Barnes sum
Two genuine real mean-value theorems on each cell of the
half-line yield a summable error. The majorant telescopes
explicitly, giving a uniform O(h) estimate as h→0, not a
formal continuum replacement of a Matsubara sum.
-/
noncomputable section
open Real Filter Set Finset
open scoped Topology
namespace AdS5CFT4.Localization.MovingBarnes
open MassKernel MassLaplacianKernel
theorem cell_error{r h:ℝ}(R:0 ≤ r)(H:0 < h):
    |h*shape (r+h)-(primitive (r+h)-primitive r)|≤96*h^2/(1+r)^2:=by
  have lt: r<r+h:=by linarith
  obtain ⟨c,hc,E⟩:=exists_hasDerivAt_eq_slope primitive shape lt primitive_continuous.continuousOn
    (fun x _↦primitive_deriv x)
  have E':primitive (r+h)-primitive r=h*shape c:=by
    rw [show r+h-r=h by ring] at E
    exact ((eq_div_iff H.ne').mp E).symm.trans (mul_comm _ _)
  obtain ⟨d,hd,F⟩:=exists_hasDerivAt_eq_slope shape slope hc.2 shape_continuous.continuousOn
    (fun x _↦shape_deriv x)
  have P:0 < r+h-c:=sub_pos.mpr hc.2
  have F':shape (r+h)-shape c=(r+h-c)*slope d:=((eq_div_iff P.ne').mp F).symm.trans (mul_comm _ _)
  have D:r≤d:=le_of_lt (hc.1.trans hd.1)
  have B:|slope d|≤96/(1+r)^2:=(slope_bound (R.trans D)).trans (by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    gcongr)
  rw [E',←mul_sub,F',abs_mul,abs_mul,abs_of_pos H,abs_of_pos P,←mul_assoc]
  calc
    _≤h*(r+h-c)*(96/(1+r)^2):=mul_le_mul_of_nonneg_left B (by positivity)
    _≤h*h*(96/(1+r)^2):=by gcongr;linarith [hc.1]
    _=_:=by ring
def reciprocal(h:ℝ)(j:ℕ):ℝ:=1/(1+h*j)
theorem telescopic_major(h:ℝ)(H:0 < h)(j:ℕ):
    96*h^2/(1+h*j)^2≤96*h*(1+h)*(reciprocal h j-reciprocal h (j+1)):=by
  let A:ℝ:=1+h*j
  have A0:0 < A:=by unfold A;positivity
  have B:0 < A+h:=by positivity
  have E:reciprocal h j-reciprocal h (j+1)=h/(A*(A+h)):=by
    unfold reciprocal A
    push_cast
    have V:1+h*((j:ℝ)+1)=1+h*j+h:=by ring
    rw [V]
    field_simp [A0.ne',B.ne']
    ring
  rw [E]
  change 96*h^2/A^2≤96*h*(1+h)*(h/(A*(A+h)))
  rw [show 96*h*(1+h)*(h/(A*(A+h)))=(96*h^2)*(1+h)/(A*(A+h)) by ring]
  apply (div_le_div_iff₀ (pow_pos A0 _) (mul_pos A0 B)).mpr
  have I:A+h≤(1+h)*A:=by unfold A;nlinarith [mul_nonneg (sq_nonneg h) (Nat.cast_nonneg j)]
  have V:=mul_le_mul_of_nonneg_left I (show 0≤96*h^2*A by positivity)
  convert V using 1 <;> ring

theorem telescope(f:ℕ→ℝ)(m:ℕ):(∑j∈range m,(f (j+1)-f j))=f m-f 0:=by
  induction m with
  | zero=>simp
  | succ m ih=>rw [sum_range_succ,ih];ring

theorem finite_error(h:ℝ)(H:0 < h)(m:ℕ):
    |(∑j∈range m,term j (1/h))-(primitive (h*m)-primitive 0)|≤
      96*h*(1+h)*(1-reciprocal h m):=by
  have F(j:ℕ):|term j (1/h)-(primitive (h*(j+1))-primitive (h*j))|≤
      96*h*(1+h)*(reciprocal h j-reciprocal h (j+1)):=by
    rw [scaled_term h H]
    have E:h*((j:ℝ)+1)=h*j+h:=by ring
    have P: h*p j=h*j+h:=by unfold p;push_cast;ring
    push_cast
    rw [P,E]
    exact (cell_error (by positivity : 0≤h*j) H).trans (telescopic_major h H j)
  calc
    _=|∑j∈range m,(term j (1/h)-(primitive (h*((j:ℝ)+1))-primitive (h*j)))|:=by
      rw [sum_sub_distrib]
      have T:=telescope (fun j:ℕ↦primitive (h*j)) m
      push_cast at T
      simp only [mul_zero] at T
      rw [T]
    _≤∑j∈range m,|term j (1/h)-(primitive (h*((j:ℝ)+1))-primitive (h*j))|:=abs_sum_le_sum_abs .. 
    _≤∑j∈range m,96*h*(1+h)*(reciprocal h j-reciprocal h (j+1)):=sum_le_sum (fun j _↦F j)
    _=_:=by
      rw [←mul_sum]
      have T:=telescope (fun j↦ -reciprocal h j) m
      have E(j:ℕ):reciprocal h j-reciprocal h (j+1)= -reciprocal h (j+1)- -reciprocal h j:=by ring
      apply congrArg (fun a:ℝ↦96*h*(1+h)*a)
      simp_rw [E,T]
      simp [reciprocal]
      ring

theorem true_strong_error(h:ℝ)(H:0 < h):|J (1/h)-1/4|≤96*h*(1+h):=by
  have A: Tendsto (fun m:ℕ↦h*m) atTop atTop:=tendsto_natCast_atTop_atTop.const_mul_atTop H
  have B:=primitive_tail.comp A
  have C: Tendsto (reciprocal h) atTop (𝓝 0):=by
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 A)
  have S:=(as_sum (1/h)).tendsto_sum_nat
  have L:=(S.sub (B.sub_const (primitive 0))).abs
  have R:=((tendsto_const_nhds (x:=(1:ℝ))).sub C).const_mul (96*h*(1+h))
  have P:(0:ℝ)-primitive 0=1/4:=by rw [primitive_zero];norm_num
  rw [P] at L
  simp only [sub_zero,mul_one] at R
  exact le_of_tendsto_of_tendsto' L R (finite_error h H)
theorem J_positive_infty:Tendsto J atTop (𝓝 (1/4:ℝ)):=by
  have I:Tendsto (fun x:ℝ↦x⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have R:=((I.const_mul 96).mul ((tendsto_const_nhds (x:=(1:ℝ))).add I))
  simp only [mul_zero,add_zero,zero_mul] at R
  rw [←tendsto_sub_nhds_zero_iff]
  apply squeeze_zero_norm' _ R
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Real.norm_eq_abs]
  have Y:=true_strong_error x⁻¹ (inv_pos.mpr hx)
  simpa [one_div,inv_inv] using Y
#print axioms cell_error
#print axioms finite_error
#print axioms true_strong_error
#print axioms J_positive_infty
end AdS5CFT4.Localization.MovingBarnes
