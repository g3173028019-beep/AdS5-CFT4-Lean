import AdS5CFT4.Localization.MassWilsonFourthMovingJets
/-! Every participating mixed divided observable and its
normalizing test under the actual Gaussian Weyl measure has
a common punctured-neighborhood L¹ envelope. This establishes
the simultaneous weak source limit without exchanging series. -/
noncomputable section
open MeasureTheory Real Filter Set Finset
open scoped Topology
namespace AdS5CFT4.Localization.MassWilson.Moving
open MassLinear MassRadius

def mean(N:ℕ)(f:cartan N→ℝ):ℝ:=(∫x,f x ∂weylMeasure N)/partition N
theorem mean_unit(N:ℕ)(f:cartan N→ℝ):avg (unitTest N) f=mean N f:=by
  unfold avg unitTest mean
  simp only [one_mul]
  rw [measure_one]
theorem mean_const(N:ℕ)(c:ℝ):mean N (fun _↦c)=c:=by
  unfold mean
  have P:partition N≠0:=(partition_pos N).ne'
  have H:(∫_:cartan N,c ∂weylMeasure N)=c*partition N:=by
    rw [←measure_one N,←integral_const_mul];simp only [mul_one]
  rw [H,mul_div_cancel_right₀ _ P]
theorem mean_scale(N:ℕ)(c:ℝ)(f:cartan N→ℝ):
    mean N (fun x↦c*f x)=c*mean N f:=by unfold mean;rw [integral_const_mul,mul_div_assoc]

theorem int_cap{N:ℕ}(f:cartan N→ℝ)(K C:ℝ)(M:Measurable f)
    (B:∀x,|f x|≤K*exp (C*size x)):Integrable f (weylMeasure N):=
  ((size_exp N C).const_mul K).mono' M.aestronglyMeasurable
    (ae_of_all _ fun x↦by rw [Real.norm_eq_abs];exact B x)
theorem intD{N:ℕ}(N0:0<N){s:ℝ}(T:|ts s|≤1):
    Integrable (D N s) (weylMeasure N):=int_cap _ 4 4 (D_meas N s) (fun x↦WilsonTriple.div_bound N0 x T)
theorem intI{N:ℕ}{s:ℝ}(S:s≠0):
    Integrable (IV (N:=N) s) (weylMeasure N):=int_cap _ (coefI N) 8 (IV_meas N s) (fun x↦Iv_bound x S)
theorem intF{N:ℕ}{s:ℝ}(S:s≠0)(S1:|s|≤1):
    Integrable (FV (N:=N) s) (weylMeasure N):=int_cap _ (coefF N) 8 (FV_meas N s) (fun x↦Fv_bound x S S1)
theorem DF_bound{N:ℕ}(N0:0<N)(x:cartan N){s:ℝ}(S:s≠0)(S1:|s|≤1)(T:|ts s|≤1):
    |D N s x*FV s x|≤4*coefF N*exp (12*size x):=by
  rw [abs_mul]
  calc
    _≤(4*exp (4*size x))*(coefF N*exp (8*size x)):=
      mul_le_mul (WilsonTriple.div_bound N0 x T) (Fv_bound x S S1) (abs_nonneg _) (by positivity)
    _=_:=by rw [show 12*size x=4*size x+8*size x by ring,exp_add];ring
theorem DI_bound{N:ℕ}(N0:0<N)(x:cartan N){s:ℝ}(S:s≠0)(T:|ts s|≤1):
    |D N s x*IV s x|≤4*coefI N*exp (12*size x):=by
  rw [abs_mul]
  calc
    _≤(4*exp (4*size x))*(coefI N*exp (8*size x)):=
      mul_le_mul (WilsonTriple.div_bound N0 x T) (Iv_bound x S) (abs_nonneg _) (by positivity)
    _=_:=by rw [show 12*size x=4*size x+8*size x by ring,exp_add];ring
theorem intDF{N:ℕ}(N0:0<N){s:ℝ}(S:s≠0)(S1:|s|≤1)(T:|ts s|≤1):
    Integrable (fun x:cartan N↦D N s x*FV s x) (weylMeasure N):=
  int_cap _ (4*coefF N) 12 ((D_meas N s).mul (FV_meas N s)) (fun x↦DF_bound N0 x S S1 T)
theorem intDI{N:ℕ}(N0:0<N){s:ℝ}(S:s≠0)(T:|ts s|≤1):
    Integrable (fun x:cartan N↦D N s x*IV s x) (weylMeasure N):=
  int_cap _ (4*coefI N) 12 ((D_meas N s).mul (IV_meas N s)) (fun x↦DI_bound N0 x S T)

theorem mean_limit{N:ℕ}(f:ℝ→cartan N→ℝ)(g:cartan N→ℝ)(K C:ℝ)
    (M:∀s,Measurable (f s))
    (B:∀ᶠ s in 𝓝[≠] 0,∀x,|f s x|≤K*exp (C*size x))
    (T:∀x,Tendsto (fun s↦f s x) (𝓝[≠] 0) (𝓝 (g x))):
    Tendsto (fun s↦mean N (f s)) (𝓝[≠] 0) (𝓝 (mean N g)):=by
  unfold mean
  apply Tendsto.div_const
  apply tendsto_integral_filter_of_dominated_convergence (fun x:cartan N↦K*exp (C*size x))
  · exact Eventually.of_forall (fun s↦(M s).aestronglyMeasurable)
  · filter_upwards [B] with s S
    exact ae_of_all _ (fun x↦by rw [Real.norm_eq_abs];exact S x)
  · exact (size_exp N C).const_mul _
  · exact ae_of_all _ T
theorem meanD_limit{N:ℕ}(N0:0<N):
    Tendsto (fun s↦mean N (D N s)) (𝓝[≠] 0) (𝓝 (mean N D0)):=by
  apply mean_limit _ _ 4 4 (D_meas N) ?_ (D_limit N0)
  filter_upwards [small] with s S
  exact fun x↦WilsonTriple.div_bound N0 x S.2.2
theorem meanF_limit(N:ℕ):
    Tendsto (fun s↦mean N (FV s)) (𝓝[≠] 0) (𝓝 (mean N F0)):=by
  apply mean_limit _ _ (coefF N) 8 (FV_meas N) ?_ F_limits
  filter_upwards [small] with s S
  exact fun x↦Fv_bound x S.1 S.2.1
theorem meanI_limit(N:ℕ):
    Tendsto (fun s↦mean N (IV s)) (𝓝[≠] 0) (𝓝 (mean N I0)):=by
  apply mean_limit _ _ (coefI N) 8 (IV_meas N) ?_ I_limit
  filter_upwards [small] with s S
  exact fun x↦Iv_bound x S.1
theorem meanDF_limit{N:ℕ}(N0:0<N):
    Tendsto (fun s↦mean N (fun x↦D N s x*FV s x)) (𝓝[≠] 0) (𝓝 (mean N (fun x↦D0 x*F0 x))):=by
  apply mean_limit _ _ (4*coefF N) 12 (fun s↦(D_meas N s).mul (FV_meas N s)) ?_ (fun x↦(D_limit N0 x).mul (F_limits x))
  filter_upwards [small] with s S
  exact fun x↦DF_bound N0 x S.1 S.2.1 S.2.2
theorem meanDI_limit{N:ℕ}(N0:0<N):
    Tendsto (fun s↦mean N (fun x↦D N s x*IV s x)) (𝓝[≠] 0) (𝓝 (mean N (fun x↦D0 x*I0 x))):=by
  apply mean_limit _ _ (4*coefI N) 12 (fun s↦(D_meas N s).mul (IV_meas N s)) ?_ (fun x↦(D_limit N0 x).mul (I_limit x))
  filter_upwards [small] with s S
  exact fun x↦DI_bound N0 x S.1 S.2.2
#print axioms meanDF_limit
#print axioms meanDI_limit
end AdS5CFT4.Localization.MassWilson.Moving
