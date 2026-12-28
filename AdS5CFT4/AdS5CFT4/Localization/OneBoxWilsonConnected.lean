import AdS5CFT4.Localization.OneBoxWilsonMassHessian

/-! Exact connected normalized mass derivative of the selected
one-box fugacity coefficient of a physical circle insertion.
We retain only the constant-in-fugacity and single real conjugate
pair of instanton sectors. The integrated defect Ward identification
is external (arXiv:2308.16575; arXiv:2409.12786).
-/
noncomputable section
open Real MeasureTheory Filter Set Finset
open scoped Topology
namespace AdS5CFT4.Localization.OneBox
open MassLocal MassLinear MassHessian MassAction MassWilson

def chosenZ {N : ℕ} (hN : 0<N) (b : Bool) (t s q m : ℝ) : ℝ :=
  weightedZ (circleTest hN b t) s m + 2*q*rawWilsonBox (N:=N) b t s m

def chosenZ1 {N : ℕ} (hN : 0<N) (b : Bool) (t s q m : ℝ) : ℝ :=
  weightedZ1 (circleTest hN b t) s m + 2*q*boxDerivative hN b t s m

def wilsonDenom {N : ℕ} (b : Bool) (t : ℝ) : ℝ :=
  ∫ x : cartan N,traceCircle b t x ∂weylMeasure N

def barnesNumer {N : ℕ} (b : Bool) (t s : ℝ) : ℝ :=
  ∫ x : cartan N,traceCircle b t x*insert s x ∂weylMeasure N

theorem chosenZ_zero {N : ℕ} (hN : 0<N) (b : Bool) (t s q : ℝ) (S0 : s≠0) :
    chosenZ hN b t s q 0=wilsonDenom (N:=N) b t := by
  rw [chosenZ,weightedZ_zero,rawWilsonBox_zero hN b t s S0]
  simp [circleTest,wilsonDenom]

@[simp] theorem chosenZ1_zero {N : ℕ} (hN : 0<N) (b : Bool) (t s q : ℝ) :
    chosenZ1 hN b t s q 0=0 := by simp [chosenZ1,weightedZ1_zero]

theorem chosenZ_derivative {N : ℕ} (hN : 0<N) (b : Bool) (t s q : ℝ)
    (S0 : s≠0) {m : ℝ} (M : m∈Ioo (-1:ℝ) 1) :
    HasDerivAt (chosenZ hN b t s q) (chosenZ1 hN b t s q m) m :=
  (d_weightedZ (circleTest hN b t) s M).add
    ((rawWilsonBox_mass_deriv hN b t s S0 M).const_mul (2*q))

theorem chosenZ1_d0 {N : ℕ} (hN : 0<N) (b : Bool) (t s q : ℝ) :
    HasDerivAt (chosenZ1 hN b t s q)
      (barnesNumer (N:=N) b t s + 2*q*boxHessian (N:=N) b t s) 0 :=
  (weightedZ1_d0 (circleTest hN b t) s).add ((boxDerivative_d0 hN b t s).const_mul (2*q))

theorem wilsonDenom_pos {N : ℕ} (hN : 0<N) (b : Bool) (t : ℝ) :
    0<wilsonDenom (N:=N) b t := by
  have H:=weightedZ_positive0 (circleTest hN b t) 0
  simpa [weightedZ_zero,circleTest,wilsonDenom] using H

theorem chosenZ_pos {N : ℕ} (hN : 0<N) (b : Bool) (t s q : ℝ) (S0 : s≠0) :
    0<chosenZ hN b t s q 0 := by
  rw [chosenZ_zero hN b t s q S0]
  exact wilsonDenom_pos hN b t

theorem chosenLog_second {N : ℕ} (hN : 0<N) (b : Bool) (t s q : ℝ) (S0 : s≠0) :
    HasDerivAt (deriv (fun m ↦ log (chosenZ hN b t s q m)))
      ((barnesNumer (N:=N) b t s+2*q*boxHessian (N:=N) b t s)/wilsonDenom (N:=N) b t) 0 := by
  have H : (0:ℝ)∈Ioo (-1:ℝ) 1 := by norm_num
  have D:=chosenZ_derivative hN b t s q S0 H
  have P: chosenZ hN b t s q 0≠0 := (chosenZ_pos hN b t s q S0).ne'
  have E : deriv (fun m↦log (chosenZ hN b t s q m)) =ᶠ[𝓝 0]
    (fun m↦chosenZ1 hN b t s q m/chosenZ hN b t s q m) := by
    filter_upwards [Ioo_mem_nhds H.1 H.2,D.continuousAt.eventually_ne P] with m M A
    exact ((chosenZ_derivative hN b t s q S0 M).log A).deriv
  apply (((chosenZ1_d0 hN b t s q).fun_div D P).congr_of_eventuallyEq E).congr_deriv
  rw [chosenZ1_zero,chosenZ_zero hN b t s q S0]
  have H0: wilsonDenom (N:=N) b t≠0 := (wilsonDenom_pos hN b t).ne'
  field_simp [H0] <;> ring

def connectedBox {N : ℕ} (b : Bool) (t s : ℝ) : ℝ :=
  boxHessian (N:=N) b t s/wilsonDenom (N:=N) b t -
  boxHessian (N:=N) b 0 s/wilsonDenom (N:=N) b 0

def connectedBarnes {N : ℕ} (b : Bool) (t s : ℝ) : ℝ :=
  barnesNumer (N:=N) b t s/wilsonDenom (N:=N) b t -
  barnesNumer (N:=N) b 0 s/wilsonDenom (N:=N) b 0

def normalizedChosen {N : ℕ} (hN : 0<N) (b : Bool) (t s q m : ℝ) : ℝ :=
  chosenZ hN b t s q m / chosenZ hN b 0 s q m

theorem normalized_chosen_response {N : ℕ} (hN : 0<N) (b : Bool) (t s q : ℝ) (S0 : s≠0) :
    deriv (deriv (fun m ↦ log (normalizedChosen hN b t s q m))) 0 =
      connectedBarnes (N:=N) b t s + 2*q*connectedBox (N:=N) b t s := by
  have H : (0:ℝ)∈Ioo (-1:ℝ) 1 := by norm_num
  have D:=chosenZ_derivative hN b t s q S0 H
  have E:=chosenZ_derivative hN b 0 s q S0 H
  have P:chosenZ hN b t s q 0≠0:=(chosenZ_pos hN b t s q S0).ne'
  have Q:chosenZ hN b 0 s q 0≠0:=(chosenZ_pos hN b 0 s q S0).ne'
  have J:deriv (fun m↦log (normalizedChosen hN b t s q m))=ᶠ[𝓝 0]
      (fun m↦deriv (fun r↦log (chosenZ hN b t s q r)) m-deriv (fun r↦log (chosenZ hN b 0 s q r)) m):=by
    filter_upwards [Ioo_mem_nhds H.1 H.2,D.continuousAt.eventually_ne P,E.continuousAt.eventually_ne Q] with m M A B
    have V:(fun r↦log (normalizedChosen hN b t s q r))=ᶠ[𝓝 m]
        (fun r↦log (chosenZ hN b t s q r)-log (chosenZ hN b 0 s q r)):=by
      filter_upwards [(chosenZ_derivative hN b t s q S0 M).continuousAt.eventually_ne A,
        (chosenZ_derivative hN b 0 s q S0 M).continuousAt.eventually_ne B] with r T U
      exact Real.log_div T U
    rw [V.deriv_eq]
    exact deriv_sub (((chosenZ_derivative hN b t s q S0 M).log A).differentiableAt)
      (((chosenZ_derivative hN b 0 s q S0 M).log B).differentiableAt)
  rw [J.deriv_eq,((chosenLog_second hN b t s q S0).fun_sub (chosenLog_second hN b 0 s q S0)).deriv]
  unfold connectedBarnes connectedBox
  ring

theorem zero_traceCircle {N : ℕ} (hN : 0<N) (b : Bool) (x : cartan N) :
    traceCircle b 0 x=1 := by
  simp [traceCircle,oneBody,Nat.ne_of_gt hN]

theorem zero_wilsonDenom {N : ℕ} (hN : 0<N) (b : Bool) :
    wilsonDenom (N:=N) b 0=partition N := by
  unfold wilsonDenom
  simp_rw [zero_traceCircle hN b]
  exact MassLinear.measure_one N

theorem connectedBox_actual {N : ℕ} (hN : 0<N) (b : Bool) (t s : ℝ) :
    connectedBox (N:=N) b t s =
      boxHessian (N:=N) b t s/wilsonDenom (N:=N) b t -
      (∫x:cartan N,regularHessian (scaled s x) ∂weylMeasure N)/partition N := by
  unfold connectedBox boxHessian
  simp_rw [zero_traceCircle hN b,one_mul,zero_wilsonDenom hN b]

#print axioms normalized_chosen_response
#print axioms connectedBox_actual
end AdS5CFT4.Localization.OneBox
