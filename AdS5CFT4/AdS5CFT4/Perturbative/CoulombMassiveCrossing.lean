import AdS5CFT4.Perturbative.CoulombMassiveRemainder

/-! # Exact crossing readout and a genuine D4F4 limit

For the Abelian external photon amplitude all three unoriented boxes
must be summed. The linear term cancels by massless on-shell
Mandelstam conservation s+t+u=0; the quadratic coefficient is nonzero.
Keep actual controlled remainder at fixed positive W mass, then take a
true punctured small-momentum limit of the massive loop amplitude.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.CoulombMassive
open Real Set Filter
open scoped Topology

def fullBox (M s t u : ℝ) := boxIntegral M s t+boxIntegral M t u+boxIntegral M u s

def quad (M s t u : ℝ) := (s^2+t^2+u^2)/(240*M^4)
def fullApprox (M s t u : ℝ) := 1/(2*M^2)+quad M s t u

def fullErr (M s t u : ℝ) :=
  (err (rho M s t)+err (rho M t u)+err (rho M u s))/(6*M^2)

theorem crossing_poly {M s t u : ℝ} (hM : 0<M) (h : s+t+u=0) :
    approx M s t+approx M t u+approx M u s=fullApprox M s t u := by
  have E : u= -s-t := by linarith
  rw [E]
  unfold approx fullApprox quad
  field_simp
  ring

theorem crossing_control {M s t u : ℝ} (hM : 0<M) (h : s+t+u=0)
    (H1 : rho M s t<1) (H2 : rho M t u<1) (H3 : rho M u s<1) :
    |fullBox M s t u-fullApprox M s t u| ≤ fullErr M s t u := by
  rw [←crossing_poly hM h]
  unfold fullBox fullErr
  have A := controlled_box hM H1
  have B := controlled_box hM H2
  have C := controlled_box hM H3
  rw [show boxIntegral M s t+boxIntegral M t u+boxIntegral M u s-
      (approx M s t+approx M t u+approx M u s)=
      (boxIntegral M s t-approx M s t)+(boxIntegral M t u-approx M t u)+
      (boxIntegral M u s-approx M u s) by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add A B)) C).trans_eq
  ring

theorem scaled_rho (M s t h : ℝ) : rho M (h*s) (h*t)=|h| * rho M s t := by
  unfold rho
  rw [abs_mul,abs_mul,←mul_max_of_nonneg _ _ (abs_nonneg h)]
  ring

abbrev punct : Filter ℝ := 𝓝[≠] (0:ℝ)
theorem id_lim : Tendsto (fun x : ℝ=>x) punct (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem err_small (r : ℝ) :
    Tendsto (fun h=>err (|h| * r)/h^2) punct (𝓝 0) := by
  have A := id_lim.abs
  simp only [abs_zero] at A
  have B := A.mul_const r
  simp only [zero_mul] at B
  have L := ((A.mul_const (r^3)).mul ((B.const_mul 3).const_add 4)).div
    ((B.const_sub 1).pow 2) (by norm_num)
  simp only [zero_mul,mul_zero,add_zero,sub_zero,one_pow,zero_div] at L
  apply L.congr'
  have E : ∀ᶠ h in punct, |h| * r<1 := B.eventually_lt_const zero_lt_one
  filter_upwards [self_mem_nhdsWithin,E] with h hh he
  have h0 : h≠0 := hh
  have D : 1-|h| * r≠0 := (sub_pos.mpr he).ne'
  dsimp [err]
  rw [mul_pow,show |h|^3=|h| * h^2 by rw [pow_succ',sq_abs]]
  field_simp [h0,D] <;>ring

theorem crossing_quadratic_lim {M : ℝ} (hM : 0<M) {s t u : ℝ} (h : s+t+u=0) :
    Tendsto (fun k=>(fullBox M (k*s) (k*t) (k*u)-1/(2*M^2))/k^2)
      punct (𝓝 (quad M s t u)) := by
  have Z : Tendsto (fun k=>|k|) punct (𝓝 0) := by simpa using id_lim.abs
  have H1 : ∀ᶠ k in punct,rho M (k*s) (k*t)<1 := by
    simp_rw [scaled_rho]
    have A := Z.mul_const (rho M s t)
    simp only [zero_mul] at A
    exact A.eventually_lt_const zero_lt_one
  have H2 : ∀ᶠ k in punct,rho M (k*t) (k*u)<1 := by
    simp_rw [scaled_rho]
    have A := Z.mul_const (rho M t u)
    simp only [zero_mul] at A
    exact A.eventually_lt_const zero_lt_one
  have H3 : ∀ᶠ k in punct,rho M (k*u) (k*s)<1 := by
    simp_rw [scaled_rho]
    have A := Z.mul_const (rho M u s)
    simp only [zero_mul] at A
    exact A.eventually_lt_const zero_lt_one
  have T := (((err_small (rho M s t)).add (err_small (rho M t u))).add
    (err_small (rho M u s))).div_const (6*M^2)
  simp only [add_zero,zero_div] at T
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds T
    (Eventually.of_forall (fun _=>abs_nonneg _))
  filter_upwards [H1,H2,H3,self_mem_nhdsWithin] with k hk1 hk2 hk3 hk0
  have Hk : k≠0:=hk0
  have hc : k*s+k*t+k*u=0 := by linear_combination k*h
  have R:=crossing_control hM hc hk1 hk2 hk3
  rw [fullApprox] at R
  have E : quad M (k*s) (k*t) (k*u)=k^2*quad M s t u := by unfold quad;ring
  rw [E] at R
  rw [show (fullBox M (k*s) (k*t) (k*u)-1/(2*M^2))/k^2-quad M s t u=
    (fullBox M (k*s) (k*t) (k*u)-(1/(2*M^2)+k^2*quad M s t u))/k^2 by
      field_simp <;>ring,abs_div,abs_of_nonneg (sq_nonneg k)]
  apply (div_le_div_of_nonneg_right R (sq_nonneg k)).trans_eq
  simp only [fullErr,scaled_rho]
  ring

theorem no_D2F4 {M : ℝ} (hM : 0<M) {s t u : ℝ} (h : s+t+u=0) :
    Tendsto (fun k=>(fullBox M (k*s) (k*t) (k*u)-1/(2*M^2))/k) punct (𝓝 0) := by
  have T:= (crossing_quadratic_lim hM h).mul id_lim
  simp only [mul_zero] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  have H : k≠0 := hk

  field_simp

#print axioms crossing_control
#print axioms crossing_quadratic_lim
#print axioms no_D2F4
end AdS5CFT4.Perturbative.CoulombMassive
