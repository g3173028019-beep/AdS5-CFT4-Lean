import AdS5CFT4.Localization.WallRadialMoments

/-! Actual arbitrary-degree protected radial hemisphere packet and
its finite measured Fourier-moment sum. The previous S⁴ orthogonal
Laguerre tower is now evaluated on the true Cartan radial variable
with the absolute sphere width 2π Re(s), not an independent fitted
state or a purely formal S-duality operator. -/
noncomputable section
open MeasureTheory Complex Polynomial Finset
open scoped ComplexConjugate FourierTransform
namespace AdS5CFT4.Localization.WallRadial
open WallCartan WallRootLimit WallGaussianPair WallGaussianLimit WallHemisphere WallObservable WallGlue

def width (s : ℂ) : ℂ := ((2*s.re:ℝ):ℂ)

def protectedPacket {n : ℕ} (k : ℕ) (s : ℂ) (x : C n) : ℂ :=
  (LP n k).eval (width s*(qrad x:ℂ))*packet s x

def protectedHemisphere {n : ℕ} (k : ℕ) (s : ℂ) : C n→ℂ :=
  classFn (protectedPacket k s)

theorem protected_alt {n : ℕ} (k : ℕ) (s : ℂ) : Alt (protectedPacket (n:=n) k s) := by
  intro p x
  unfold protectedPacket qrad
  rw [(weyl p).norm_map,alt_packet s p x]
  ring

theorem protected_expand {n : ℕ} (k : ℕ) (s : ℂ) (m x : C n) :
    chi x m*protectedPacket k s x =
      ∑j ∈ range ((LP n k).natDegree+1),
        (LP n k).coeff j*(width s)^j*jet j s m x := by
  unfold protectedPacket
  rw [Polynomial.eval_eq_sum_range,Finset.sum_mul,Finset.mul_sum]
  simp_rw [mul_pow]
  apply sum_congr rfl;intro j _
  unfold jet;ring

theorem protected_packet_i {n : ℕ} (k : ℕ) {s : ℂ} (S : 0<s.re) :
    Integrable (protectedPacket (n:=n) k s) := by
  have E (x:C n):chi x 0=1:=by simp [chi]
  have H: Integrable (fun x:C n ↦chi x 0*protectedPacket k s x) := by
    simp_rw [protected_expand]
    exact integrable_finsetSum _ (fun j _ ↦(jet_i j S (0:C n)).const_mul _)
  simpa [E] using H

theorem protected_fourier {n : ℕ} (N : 0<n) (k : ℕ) {s : ℂ} (S : 0<s.re) (m : C n) :
    (∫x,chi x m*protectedPacket k s x)=
      ∑j ∈ range ((LP n k).natDegree+1),
        (LP n k).coeff j*(width s)^j*momentClosed j s m := by
  simp_rw [protected_expand]
  rw [integral_finsetSum _ (fun j _ ↦(jet_i j S m).const_mul _)]
  simp_rw [integral_const_mul]
  apply sum_congr rfl;intro j _
  change _=(LP n k).coeff j*(width s)^j*_
  rw [show (∫x,jet j s m x)=moment j s m from rfl,all_moments N j S]

/-- Cleared exact quiver S-wall action on an actual alternating
integrable packet, with collision-zero internal factors. Schwartz
regularity is not needed for this single application. -/
theorem cleared_S {n : ℕ} (f : C n→ℂ) (F : Alt f) (I : Integrable f) (m : C n) :
    Complex.I^(n.choose 2)*rad m*S (classFn f) m=(∫x,chi x m*f x) := by
  have J:Complex.I^(n.choose 2)*rad m*S (classFn f) m=reduced f m:=by
    unfold S reduced
    rw [mul_div_assoc',←integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    exact WallObservable.point m x f
  rw [J,integral_l1 _ I F,←WallCartan.fourier]

theorem protected_S_finite {n : ℕ} (N : 0<n) (k : ℕ) {s : ℂ} (S0 : 0<s.re) (m : C n) :
    Complex.I^(n.choose 2)*rad m*S (protectedHemisphere k s) m=
      ∑j ∈ range ((LP n k).natDegree+1),
        (LP n k).coeff j*(width s)^j*momentClosed j s m := by
  rw [protectedHemisphere,cleared_S _ (protected_alt k s) (protected_packet_i k S0),protected_fourier N k S0]

lemma width_eq (s : ℂ) : width s=s+conj s := by
  apply Complex.ext <;>simp [width] <;>ring

lemma width_inv (s : ℂ) : width s⁻¹=s⁻¹+(conj s)⁻¹ := by
  rw [width_eq,map_inv₀]

lemma LP_one (n : ℕ) : LP n 1 = X-C (αc n) := by
  unfold LP
  simp [TTStarLaguerreTower.P,αc]

lemma LP_two (n : ℕ) : LP n 2 = X^2-C (2*(αc n+1))*X+C (αc n*(αc n+1)) := by
  unfold LP
  simp only [TTStarLaguerreTower.P,Polynomial.derivative_one,mul_one,sub_zero,
    Polynomial.derivative_sub,Polynomial.derivative_X,Polynomial.derivative_C,
    map_sub,map_mul,Polynomial.map_C,Polynomial.map_X,ofReal_add,ofReal_natCast,ofReal_one,αc]
  simp
  rw [show Polynomial.C (2:ℂ)=(2:ℂ[X]) by exact Polynomial.C_ofNat 2]
  ring

#print axioms protected_packet_i
#print axioms protected_S_finite
end AdS5CFT4.Localization.WallRadial
