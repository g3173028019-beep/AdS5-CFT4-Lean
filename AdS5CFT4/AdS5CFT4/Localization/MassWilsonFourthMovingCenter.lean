import AdS5CFT4.Localization.MassWilsonFourthMovingMeasure
/-! Exact normalized difference before taking either weak limit.
Write the literal Wilson insertion as 1+t²D_t on the punctured
physical weak scale. This cancels constant contact terms and avoids
subtracting two separate weak asymptotic expansions. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.MassWilson.Moving
open MassAction MassLinear AdS5CFT4.SUSY.SphereFourth

def TestS{N:ℕ}(N0:0<N)(s:ℝ):Test N:=circleTest N0 true (ts s)
def normS(N:ℕ)(s:ℝ):ℝ:=1+(ts s)^2*mean N (D N s)
def cov(N:ℕ)(s:ℝ)(f:cartan N→ℝ):ℝ:=
  (mean N (fun x↦D N s x*f x)-mean N (D N s)*mean N f)/normS N s

theorem source_expand{N:ℕ}(N0:0<N){s:ℝ}(S:s≠0)(x:cartan N):
    (TestS N0 s).w x=1+(ts s)^2*D N s x:=by
  change WilsonTriple.S N (ts s) x=_
  unfold D WilsonTriple.divided
  field_simp [ts_ne S]
  ring

theorem denominator_eq{N:ℕ}(N0:0<N){s:ℝ}(S:s≠0)
    (ID:Integrable (D N s) (weylMeasure N)):
    (∫x,(TestS N0 s).w x ∂weylMeasure N)=partition N*normS N s:=by
  simp_rw [source_expand N0 S]
  rw [integral_add (show Integrable (fun _:cartan N↦(1:ℝ)) (weylMeasure N) from observable_int (unitTest N)) (ID.const_mul _),integral_const_mul]
  have C:(∫_:cartan N,(1:ℝ) ∂weylMeasure N)=partition N:=measure_one N
  rw [C]
  unfold normS mean
  field_simp [(partition_pos N).ne']
  <;>ring

theorem norm_pos{N:ℕ}(N0:0<N){s:ℝ}(S:s≠0)
    (ID:Integrable (D N s) (weylMeasure N)):0<normS N s:=by
  have P:=denominator_pos (TestS N0 s)
  rw [denominator_eq N0 S ID] at P
  exact pos_of_mul_pos_right P (partition_pos N).le

theorem source_int{N:ℕ}(N0:0<N){s:ℝ}(S:s≠0)(f:cartan N→ℝ)
    (IF:Integrable f (weylMeasure N))(IX:Integrable (fun x↦D N s x*f x) (weylMeasure N)):
    Integrable (fun x↦(TestS N0 s).w x*f x) (weylMeasure N):=by
  apply (IF.add (IX.const_mul ((ts s)^2))).congr
  filter_upwards with x
  rw [source_expand N0 S]
  dsimp only [Pi.add_apply]
  ring

theorem weighted_avg_eq{N:ℕ}(N0:0<N){s:ℝ}(S:s≠0)(f:cartan N→ℝ)
    (ID:Integrable (D N s) (weylMeasure N))(IF:Integrable f (weylMeasure N))
    (IX:Integrable (fun x↦D N s x*f x) (weylMeasure N)):
    avg (TestS N0 s) f=(mean N f+(ts s)^2*mean N (fun x↦D N s x*f x))/normS N s:=by
  unfold avg
  have H(x:cartan N):(TestS N0 s).w x*f x=f x+(ts s)^2*(D N s x*f x):=by
    rw [source_expand N0 S]
    ring
  simp_rw [H]
  rw [integral_add IF (IX.const_mul _),integral_const_mul,denominator_eq N0 S ID]
  have J:(∫x,f x ∂weylMeasure N)+(ts s)^2*(∫x,D N s x*f x ∂weylMeasure N)=
      partition N*(mean N f+(ts s)^2*mean N (fun x↦D N s x*f x)):=by
    unfold mean
    field_simp [(partition_pos N).ne']
    <;>ring
  rw [J,mul_div_mul_left _ _ (partition_pos N).ne']

theorem weighted_cov{N:ℕ}(N0:0<N){s:ℝ}(S:s≠0)(f:cartan N→ℝ)
    (ID:Integrable (D N s) (weylMeasure N))(IF:Integrable f (weylMeasure N))
    (IX:Integrable (fun x↦D N s x*f x) (weylMeasure N)):
    avg (TestS N0 s) f=mean N f+(ts s)^2*cov N s f:=by
  rw [weighted_avg_eq N0 S f ID IF IX]
  unfold cov
  field_simp [(norm_pos N0 S ID).ne']
  unfold normS
  ring

theorem avg_affine{N:ℕ}(W:Test N)(f:cartan N→ℝ)(c k:ℝ)
    (I:Integrable (fun x↦W.w x*f x) (weylMeasure N)):
    avg W (fun x↦c+k*f x)=c+k*avg W f:=by
  unfold avg
  simp_rw [show ∀x:cartan N,W.w x*(c+k*f x)=c*W.w x+k*(W.w x*f x) by intro;ring]
  rw [integral_add ((observable_int W).const_mul _) (I.const_mul _),integral_const_mul,integral_const_mul]
  field_simp [(denominator_pos W).ne']
  <;>ring

def CF(N:ℕ)(s:ℝ):ℝ:=cov N s (FV s)
def CI(N:ℕ)(s:ℝ):ℝ:=cov N s (IV s)
theorem actual_moving_formula{N:ℕ}(N0:0<N){s:ℝ}(S:s≠0)(S1:|s|≤1)(T:|ts s|≤1):
    circleFourth N0 true s (ts s)/(s^2*(ts s)^2)=
      CF N s-3*s^2*CI N s*(2*mean N (IV s)+(ts s)^2*CI N s):=by
  unfold circleFourth
  rw [measured_difference]
  change (avg (TestS N0 s) _-3*(avg (TestS N0 s) _)^2-
      (avg (unitTest N) _-3*(avg (unitTest N) _)^2))/_=_
  have H1:(fun x:cartan N↦3*(MassAction.insert s x)^2+L4 s x 0)=fun x↦contact N+s^2*FV s x:=by
    funext x
    unfold FV
    field_simp [S]
    ring
  have H2:(MassAction.insert (N:=N) s)=(fun x↦(0:ℝ)+s^2*IV s x):=by
    funext x;unfold IV;field_simp [S] <;>ring
  rw [H1,H2,avg_affine _ _ _ _ (source_int N0 S _ (intF S S1) (intDF N0 S S1 T)),
    avg_affine _ _ _ _ (source_int N0 S _ (intI S) (intDI N0 S T))]
  -- The same affine rule for the literal vacuum insertion.
  have IF:Integrable (fun x:cartan N↦(unitTest N).w x*FV s x) (weylMeasure N):=by simpa [unitTest] using (intF (N:=N) S S1)
  have II:Integrable (fun x:cartan N↦(unitTest N).w x*IV s x) (weylMeasure N):=by simpa [unitTest] using (intI (N:=N) S)
  rw [avg_affine _ _ _ _ IF,avg_affine _ _ _ _ II,mean_unit,mean_unit]
  rw [weighted_cov N0 S _ (intD N0 T) (intF S S1) (intDF N0 S S1 T),
    weighted_cov N0 S _ (intD N0 T) (intI S) (intDI N0 S T)]
  unfold CF CI
  field_simp [S,ts_ne S]
  <;>ring
#print axioms actual_moving_formula
end AdS5CFT4.Localization.MassWilson.Moving
