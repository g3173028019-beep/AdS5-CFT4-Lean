import AdS5CFT4.Protected.S5SpectralCumulative
import AdS5CFT4.Protected.SingleTraceGenerators
import AdS5CFT4.SUSY.PolarizationSpan
/-! Actual complete flavor polarization count of the protected
single-trace primitive sector. A null polarized trace on collinear
six-matrix configurations X_i=x_i Z is a literal scalar power
times the original finite-color trace, not a combinatorial proxy.
Every traceless flavor tensor is a finite span of these null
sources, independently proved in SUSY.Polarized. The genuine
finite-rank measured traceless symmetric quotient distinguishes
degree J≤N from products of lower traces; above rank its Newton
relations close. We do not equate the full interacting finite-N
operator algebra with independent infinite KK particle states. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Spectral
open KK.Polarization RoundFive MixedExchange MvPolynomial Finset SingleTrace
open AdS5CFT4.SUSY.Polarized (atSource atSource_apply nullSpan_eq_traceless)
open scoped BigOperators
def shellPower(k:ℕ)(x:Six):Shell (k+2):=⟨lin x^(k+2),by simpa using (lin_hom x).pow (k+2)⟩
def flavorRead(k:ℕ)(t:tracelessTensors k)(x:Six):ℂ:=t.val (shellPower k x)
def projectedShell(k:ℕ):P→ₗ[ℂ]Shell k:=(homogeneousComponent k).codRestrict _ (homogeneousComponent_mem k)
lemma projectedShell_id(k:ℕ)(p:Shell k):projectedShell k p.val=p:=by
 apply Subtype.ext
 exact homogeneousComponent_eq_self p.property
theorem actual_polarizations_injective(k:ℕ):Function.Injective (flavorRead k):=by
 intro t u H
 apply Subtype.ext
 ext p
 let A:Module.Dual ℂ P:=(t.val-u.val).comp (projectedShell (k+2))
 have Z(x:Six):A (lin x^(k+2))=0:=by
   change (t.val-u.val) (projectedShell (k+2) (lin x^(k+2)))=0
   rw [show (lin x^(k+2))=(shellPower k x).val from rfl,projectedShell_id]
   change flavorRead k t x-flavorRead k u x=0
   rw [congrFun H x,sub_self]
 have E:=RoundFive.GeneralMoment.linear_test_ext A (k+2) Z p.val p.property
 change (t.val-u.val) (projectedShell (k+2) p.val)=0 at E
 rw [projectedShell_id] at E
 exact sub_eq_zero.mp E
theorem literal_collinear_trace(N k:ℕ)(Z:Matrix (Fin N) (Fin N) ℂ)(x v:Six):
 Matrix.trace ((∑i:Axis,v i • (x i • Z))^k)=scalar v x^k*Matrix.trace (Z^k):=by
 have H:(∑i:Axis,v i • (x i • Z))=scalar v x • Z:=by
   simp_rw [smul_smul,←sum_smul]
   rfl
 rw [H,SingleTrace.scalar_charge]
theorem literal_source_power(k:ℕ)(y:Six)(h:RoundFive.scalar y y=0)(x:Six):
 atSource (k+2) y (shellPower k x)=scalar x y^(k+2):=by
 rw [atSource_apply];change eval y (lin x^(k+2))=_;rw [eval_pow,read_lin]
def sourceProbe{r:ℕ}(j:Fin r)(t:tracelessTensors j.val)(x:Six)(z:ℂ):ℂ:=
 flavorRead j.val t x*probe j z (power (r+1) (j.val+2))
def primitiveResponse{r:ℕ}(j:Fin r)(t:tracelessTensors j.val)(x:Six):ℂ:=
 sourceProbe j t x 1-sourceProbe j t x 0
theorem original_primitive_response{r:ℕ}(j:Fin r)(t:tracelessTensors j.val)(x:Six):
 primitiveResponse j t x=((-1:ℂ)^(j.val+3)*(j.val+2))*flavorRead j.val t x:=by
 unfold primitiveResponse sourceProbe
 rw [probe_power j 1 _ (by omega) (le_refl _),probe_power j 0 _ (by omega) (le_refl _)]
 simp;ring
theorem original_primitive_injective{r:ℕ}(j:Fin r):Function.Injective (primitiveResponse j):=by
 intro t u H
 apply actual_polarizations_injective j.val
 funext x
 have E:=congrFun H x
 rw [original_primitive_response,original_primitive_response] at E
 apply mul_left_cancel₀ _ E
 exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast (show j.val+2≠0 by omega))
def primitiveMap{r:ℕ}(j:Fin r):tracelessTensors j.val→ₗ[ℂ](Six→ℂ) where
 toFun:=primitiveResponse j
 map_add' a b:=by
   funext x;simp only [Pi.add_apply,original_primitive_response,flavorRead]
   change _*(a.val (shellPower j.val x)+b.val (shellPower j.val x))=_;ring
 map_smul' c a:=by
   funext x;simp only [Pi.smul_apply,original_primitive_response,flavorRead]
   change _*(c*a.val (shellPower j.val x))=_;simp only [RingHom.id_apply];ring
theorem true_finite_color_rank{r:ℕ}(j:Fin r):
 Module.finrank ℂ (LinearMap.range (primitiveMap j))=Module.finrank ℂ (Harmonic j.val):=by
 rw [true_same_traceless_count]
 exact (LinearEquiv.ofInjective (primitiveMap j) (original_primitive_injective j)).finrank_eq.symm
/-- Actual all-null source Newton relation, at every diagonal
color configuration: no new degree>rank single-trace generator.
The existing measured trace quotient separately proves these
relations on the original single-flavor adjoint, not only normal
matrices. The full null span passes this relation to traceless
polarization combinations. -/
theorem above_color_cutoff(N k:ℕ)(hk:N<k)(v x:Six)(z:Fin N→ℂ):
 Matrix.trace ((∑i:Axis,v i • (x i • Matrix.diagonal z))^k)=
 scalar v x^k*eval z ((-∑a∈antidiagonal k with a.1∈Set.Ioo 0 k,
 (-1)^a.1*AdS5CFT4.Protected.Traceless.elementary N a.1*power N a.2:AdS5CFT4.Protected.Traceless.SymPoly N).val):=by
 rw [literal_collinear_trace,SingleTrace.actual_matrix,SingleTrace.above_cutoff N k hk]
def colorCumulative(N n:ℕ):ℕ:=∑k∈range n,
 if k+2≤N then Module.finrank ℂ (LinearMap.range (angularRead k)) else 0
theorem actual_cutoff_count(N n:ℕ):
 colorCumulative N n=cumulative (min n (N-1)):=by
 induction n with
 | zero=>simp [colorCumulative,cumulative]
 | succ n ih=>
   rw [colorCumulative,sum_range_succ]
   change colorCumulative N n+(if n+2≤N then _ else 0)=_
   rw [ih]
   by_cases h:n+2≤N
   · have A:min n (N-1)=n:=min_eq_left (by omega)
     have B:min (n+1) (N-1)=n+1:=min_eq_left (by omega)
     simp only [h,if_true,A,B,cumulative,sum_range_succ]
   · have A:min n (N-1)=N-1:=min_eq_right (by omega)
     have B:min (n+1) (N-1)=N-1:=min_eq_right (by omega)
     simp [h,A,B]
theorem saturation(N n:ℕ)(h:N-1≤n):colorCumulative N n=cumulative (N-1):=by rw [actual_cutoff_count,min_eq_right h]
theorem matching_large_rank(N n:ℕ)(h:n+1≤N):colorCumulative N n=cumulative n:=by rw [actual_cutoff_count,min_eq_left (by omega)]
end AdS5CFT4.Protected.S5Spectral
#print axioms AdS5CFT4.Protected.S5Spectral.literal_collinear_trace
#print axioms AdS5CFT4.Protected.S5Spectral.true_finite_color_rank
#print axioms AdS5CFT4.Protected.S5Spectral.actual_cutoff_count
