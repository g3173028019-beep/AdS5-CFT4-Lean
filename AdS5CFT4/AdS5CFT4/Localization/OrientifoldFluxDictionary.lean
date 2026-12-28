import AdS5CFT4.Localization.OrientifoldRP5
import AdS5CFT4.Localization.CircleImageFlux
import AdS5CFT4.Moduli.D3Newton
import AdS5CFT4.Gauge.AnomalyLedger
import AdS5CFT4.Localization.CommutingGasScaling
/-! # Actual RP5 quotient flux and five-dimensional EH normalization
The supplied IIB D3 magnetic five-form normalization is the same
as Moduli.D3Flux. Derive the true normal derivative in the chosen
three-complex-coordinate sphere, descend the angular density
through the actual free antipodal quotient, and integrate over
its genuine half-volume angular measure. The external EH
coefficient on the local product gives the reduced G5. With
independent quantization of the shifted effective flux N5, the
classical gravitational normalization is N5²/2.
The O3-plane charge shift and correspondence to SO/USp group
variants are external physical inputs, not inferred from the
quotient volume alone. Exact finite-rank gauge-field anomaly
from the previously verified multiplet free/R-current counting
is compared to this classical answer, not identified with it.
-/
noncomputable section
open Real Complex MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.OrientifoldFluxDictionary
open OrientifoldRP5 CircleImageFlux
open Protected.RoundFive

def radialWarp(h C:ℝ)(x:T):ℝ:=h+C/‖x‖^4
theorem actual_normal_ray(h C:ℝ){r:ℝ}(R:0<r)(s:S):
    HasDerivAt (fun t:ℝ↦radialWarp h C ((r+t)•s.val)) (-4*C/r^5) 0:=by
  have F:HasDerivAt (radial 4 C) (-4*C/r^5) (r+0):=by simpa using actual_radial_derivative 4 C R
  have D:=F.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add r)
  have D':HasDerivAt (fun t:ℝ↦h+radial 4 C (r+t)) (-4*C/r^5) 0:=by
    simpa [Function.comp_def,add_comm] using D.const_add h
  apply D'.congr_of_eventuallyEq
  have H:∀ᶠ t:ℝ in 𝓝 0,0<r+t:=by
    have C:Continuous (fun t:ℝ↦r+t):=by fun_prop
    exact C.continuousAt.eventually (lt_mem_nhds (show 0<r+0 by simpa using R))
  filter_upwards [H] with t T
  unfold radialWarp radial
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos T,norm_eq_of_mem_sphere s,mul_one]

def magneticAngular(gs h C r:ℝ)(R:0<r):RP5→ℝ:=
  Quotient.lift (fun s:S↦(-r^5/gs)*
    deriv (fun t:ℝ↦radialWarp h C ((r+t)•s.val)) 0)
    (fun s t _↦by rw [(actual_normal_ray h C R s).deriv,(actual_normal_ray h C R t).deriv])
theorem magnetic_density(gs h C:ℝ){r:ℝ}(R:0<r)(p:RP5):
    magneticAngular gs h C r R p=(-r^5/gs)*(-4*C/r^5):=by
  induction p using Quotient.inductionOn with | _ s =>
    unfold magneticAngular
    rw [Quotient.lift_mk,(actual_normal_ray h C R s).deriv]
def measuredFlux(gs h C r:ℝ)(R:0<r):ℝ:=∫p:RP5,magneticAngular gs h C r R p ∂rpAngular
theorem actual_flux(gs h C:ℝ){r:ℝ}(R:0<r):
    measuredFlux gs h C r R=2*Real.pi^3*C/gs:=by
  unfold measuredFlux
  simp_rw [magnetic_density gs h C R]
  rw [integral_const,smul_eq_mul,actual_rp_area]
  by_cases G:gs=0
  · simp [G]
  · field_simp [G,R.ne'];ring
theorem flux_radius{gs α r:ℝ}(G:0<gs)(R:0<r)(h C N5:ℝ):
    measuredFlux gs h C r R=(2*Real.pi)^4*α^2*N5↔C=8*Real.pi*gs*α^2*N5:=by
  rw [actual_flux gs h C R]
  have H:(2*Real.pi)^4*α^2*N5=(2*Real.pi^3/gs)*(8*Real.pi*gs*α^2*N5):=by
    field_simp [G.ne'];ring
  rw [H,show 2*Real.pi^3*C/gs=(2*Real.pi^3/gs)*C by ring,mul_right_inj' (by positivity)]

def reducedEH(L G10 R:ℝ):ℝ:=∫_:RP5,L^5*R/(16*Real.pi*G10) ∂rpAngular
theorem actual_EH(L G10 R:ℝ):
    reducedEH L G10 R=(Real.pi^3*L^5/2)*R/(16*Real.pi*G10):=by
  rw [reducedEH,integral_const,smul_eq_mul,actual_rp_area]
  ring
def EHMatches(L G10 G5:ℝ):Prop:=∀R:ℝ,reducedEH L G10 R=R/(16*Real.pi*G5)
theorem lower_newton{L G10 G5:ℝ}(L0:0<L)(G:0<G10)(G5p:0<G5):
    EHMatches L G10 G5↔G5=G10/(Real.pi^3*L^5/2):=by
  constructor
  · intro H
    have K:=H 1
    rw [actual_EH] at K
    apply (eq_div_iff (by positivity)).2
    field_simp [L0.ne',G.ne',G5p.ne',Real.pi_ne_zero] at K
    linarith only [K]
  · rintro rfl R
    rw [actual_EH]
    field_simp [L0.ne',G.ne',Real.pi_ne_zero]
    <;>ring

theorem bulk_normalization{gs α L G10 G5 r N5:ℝ}(G:0<gs)(A:0<α)(L0:0<L)
    (G0:0<G10)(G5p:0<G5)(R:0<r)
    (F:measuredFlux gs 1 (L^4) r R=(2*Real.pi)^4*α^2*N5)
    (IIB:16*Real.pi*G10=(2*Real.pi)^7*gs^2*α^4)
    (EH:EHMatches L G10 G5):
    Real.pi*L^3/(8*G5)=N5^2/2:=by
  have C: L^4=8*Real.pi*gs*α^2*N5:=(flux_radius G R 1 (L^4) N5).mp F
  rw [(lower_newton L0 G0 G5p).mp EH]
  have I:G10=8*Real.pi^6*gs^2*α^4:=by
    apply (mul_left_cancel₀ (show (16:ℝ)*Real.pi≠0 by positivity))
    linear_combination IIB
  rw [I]
  field_simp [G.ne',A.ne',L0.ne',Real.pi_ne_zero]
  linear_combination (L^4+8*Real.pi*gs*α^2*N5)*C

/-- Root-space count: use the actual ordered positive pair type and
already certified 2|P|=n²−n. Each pair contributes two positive
root forms and each positive root has one positive and one
negative Lie-algebra component. The standard Cartan/root-space
decomposition is physical algebra input for B,C,D. -/
def evenOrthDim(n:ℕ):ℕ:=n+2*Fintype.card (CommutingOrbitGram.Pair n×Fin 2)
def oddSymplDim(n:ℕ):ℕ:=n+2*Fintype.card ((CommutingOrbitGram.Pair n×Fin 2)⊕Fin n)
theorem pair_count_real(n:ℕ):2*(CommutingGasMeasure.count n:ℝ)=(n:ℝ)^2-n:=by
  have N:n ≤ n*n:=by
    by_cases H:n=0
    · simp [H]
    · simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (Nat.one_le_iff_ne_zero.mpr H)
  have H:=congrArg (fun k:ℕ↦(k:ℝ)) (CommutingGasScaling.count_twice n)
  simpa [Nat.cast_sub N,pow_two] using H
theorem actual_even_dimension(n:ℕ):(evenOrthDim n:ℝ)=(n:ℝ)*(2*n-1):=by
  unfold evenOrthDim
  simp [Fintype.card_prod]
  have H:=pair_count_real n
  unfold CommutingGasMeasure.count at H
  linarith only [H]
theorem actual_odd_dimension(n:ℕ):(oddSymplDim n:ℝ)=(n:ℝ)*(2*n+1):=by
  unfold oddSymplDim
  simp [Fintype.card_prod,Fintype.card_sum]
  have H:=pair_count_real n
  unfold CommutingGasMeasure.count at H
  linarith only [H]

inductive Plane where
  | negative | stuck | positive | shiftedPositive
def charge:Plane→ℝ
  | .negative => -1/4
  | .stuck => 1/4
  | .positive => 1/4
  | .shiftedPositive => 1/4
def adjDim(p:Plane)(n:ℕ):ℕ:=match p with
  | .negative => evenOrthDim n
  | _=>oddSymplDim n
def fieldA(p:Plane)(n:ℕ):ℝ:=(Gauge.Anomaly.freeA (adjDim p n):ℝ)
def fieldC(p:Plane)(n:ℕ):ℝ:=(Gauge.Anomaly.freeC (adjDim p n):ℝ)
def shiftedFlux(p:Plane)(n:ℕ):ℝ:=n+charge p
theorem field_anomalies_equal(p:Plane)(n:ℕ):
    fieldA p n=fieldC p n:=by
  unfold fieldA fieldC
  rw [(Gauge.Anomaly.free_count _).1,(Gauge.Anomaly.free_count _).2]
theorem actual_classical_difference(p:Plane)(n:ℕ):
    (shiftedFlux p n)^2/2-fieldA p n=1/32:=by
  unfold fieldA shiftedFlux
  rw [(Gauge.Anomaly.free_count _).1]
  push_cast
  cases p
  · unfold adjDim charge
    rw [actual_even_dimension];ring
  all_goals unfold adjDim charge
  all_goals rw [actual_odd_dimension];ring
#print axioms actual_normal_ray
#print axioms flux_radius
#print axioms bulk_normalization
#print axioms actual_even_dimension
#print axioms actual_classical_difference
end AdS5CFT4.Localization.OrientifoldFluxDictionary
