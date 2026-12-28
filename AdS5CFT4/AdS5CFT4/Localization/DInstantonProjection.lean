import AdS5CFT4.Localization.DInstantonAngular
import AdS5CFT4.Localization.DInstantonBoundary
/-! # Actual finite-rank gauge angular projections of two independent ten-dimensional multipoles
The scalar trace contaminating the second radial jet is removed by the
same SU(N) χ integral, with its computed nontrivial norms 1/6 and 5/144.
The output is the raw Δ=5 and 6 boundary kernels, not a proposed absolute
normalization of composite gauge operators carrying the additional modes. -/
open Real Finset MeasureTheory
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.DInstantonProjection
open AdS5CFT4.Protected.Witten AdS5CFT4.Moduli DInstantonProduct DInstantonBoundary
open DInstantonAngular InstantonChiSphere
local instance : IsFiniteMeasure sphereMeasure := inferInstanceAs (IsFiniteMeasure ((MeasureTheory.volume:Measure D3Transverse).toSphere))
def measure (n:ℕ) (ρ:ℝ) (G:FiveSphere→ℝ) :=
  cartesian n ρ G (fun _ ↦1)/cartesian n ρ (fun _ ↦1) (fun _ ↦1)
private theorem continuous_cos (ν:FiveSphere):Continuous (fun ω:FiveSphere ↦cosAngle ω ν) := by
  unfold cosAngle transverseDot;apply continuous_finsetSum;intro i _
  exact (((PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) i).comp continuous_subtypeVal).mul_const (ν.val i))
theorem polynomial {ρ:ℝ} (h:0<ρ) (n:ℕ) (ν:FiveSphere) (u v z:ℝ):
    measure n ρ (fun ω ↦u*cosAngle ω ν^4+v*cosAngle ω ν^2+z)=u/16+v/6+z := by
  have E:=gauge_variance h n ν
  simp only [angular_exact h] at E
  have C (k:ℕ) : Integrable (fun ω:FiveSphere ↦cosAngle ω ν^k) sphereMeasure :=
    ((continuous_cos ν).pow k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold measure;rw [angular_exact h];have CI:Integrable (fun s:FiveSphere ↦u*cosAngle s ν^4+v*cosAngle s ν^2) sphereMeasure:=((C 4).const_mul u).add ((C 2).const_mul v)
  rw [integral_add CI (integrable_const z),
    integral_add ((C 4).const_mul u) ((C 2).const_mul v),integral_const_mul,integral_const_mul,integral_const,
    smul_eq_mul,fiveSphere_area]
  obtain ⟨E₁,E₂⟩:=E
  calc (u*(∫s:FiveSphere,cosAngle s ν^4 ∂sphereMeasure)+v*(∫s:FiveSphere,cosAngle s ν^2 ∂sphereMeasure)+π^3*z)/π^3 =
      u*((∫s:FiveSphere,cosAngle s ν^4 ∂sphereMeasure)/π^3)+v*((∫s:FiveSphere,cosAngle s ν^2 ∂sphereMeasure)/π^3)+z := by field_simp [pi_ne_zero] <;>ring
       _=_:=by rw [E₁,E₂];ring
theorem measured_KK {ρ:ℝ} (h:0<ρ) (n:ℕ) (a x:E4) (ν:FiveSphere):
    measure n ρ (fun ω ↦cosAngle ω ν*deriv (profile ρ (A a x ρ) (ρ*cosAngle ω ν)) 0)/(1/6)=8*ρ^5/(A a x ρ)^5 ∧
    measure n ρ (fun ω ↦(cosAngle ω ν^2-1/6)*(deriv (deriv (profile ρ (A a x ρ) (ρ*cosAngle ω ν))) 0/2))/(5/144)=
      40*ρ^6/(A a x ρ)^6 := by
  let L:=8*ρ^5/(A a x ρ)^5
  let Q:=40*ρ^6/(A a x ρ)^6
  let Z:=(20/3:ℝ)*ρ^6/(A a x ρ)^6-4*ρ^4/(A a x ρ)^5
  constructor
  · have e (ω:FiveSphere):cosAngle ω ν*deriv (profile ρ (A a x ρ) (ρ*cosAngle ω ν)) 0=
        0*cosAngle ω ν^4+L*cosAngle ω ν^2+0 := by rw [(first_multipole a x h ν ω).deriv];unfold L;ring
    simp_rw [e];rw [polynomial h];change _=L;ring
  · have e (ω:FiveSphere):(cosAngle ω ν^2-1/6)*(deriv (deriv (profile ρ (A a x ρ) (ρ*cosAngle ω ν))) 0/2)=
        Q*cosAngle ω ν^4+(Z-Q/3)*cosAngle ω ν^2+(Q/36-Z/6) := by
      rw [second_multipole a x h ν ω];change (_-1/6)*(Q*(_-1/6)+Z)=_;ring
    simp_rw [e];rw [polynomial h];change _=Q;ring
#print axioms measured_KK
end AdS5CFT4.Localization.DInstantonProjection

