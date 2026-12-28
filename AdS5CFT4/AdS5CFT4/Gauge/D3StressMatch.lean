import AdS5CFT4.Moduli.D3Newton
import AdS5CFT4.Gauge.EinsteinWeyl
import AdS5CFT4.Gauge.StressNormalization

/-! # Two independently normalized routes to the planar stress coefficient

The bulk equality is conditional on quantized physical five-flux, standard
IIB Newton normalization, reducing the zero-mode Einstein–Hilbert density,
and identifying two on-shell curvature responses with the boundary anomaly.
No G₅∼N calibration or a=c is inserted. The boundary computation instead
counts the actual finite traceless colour dimension and uses separate
Gaussian Green functions. The order-one difference is measured, not cured
by assuming a quantum bulk loop or quantum CFT nonrenormalisation. -/
noncomputable section
namespace AdS5CFT4.Gauge.HolographicStress
open AdS5CFT4.Moduli Einstein

/-- All independent physical inputs are directly displayed in the hypotheses;
the last equation compares the Einstein coefficient in standard C_T units with
the literal free SU(N) shear correlation at arbitrary nonzero separation. -/
theorem flux_to_stress {gs α L G10 G5 r : ℝ} (hg : 0<gs) (hα : 0<α)
    (hL : 0<L) (h10 : 0<G10) (h5 : 0<G5) (hr : 0<r) (N : ℕ) (hN : 0<N)
    (quantized : magneticFiveFlux gs 1 (L^4) r = (2*Real.pi)^4*α^2*N)
    (iib : 16*Real.pi*G10 = (2*Real.pi)^7*gs^2*α^4)
    (reduced : EHZeroModeMatches L G10 G5)
    (a c : ℝ) (bS : FGJet (sectionRic sphereK)) (bP : FGJet (sectionRic cylinderK))
    (sph : anomaly a c (sectionRiemSq sphereK) (sectionRic sphereK) = logResponse L G5 bS)
    (prod : anomaly a c (sectionRiemSq cylinderK) (sectionRic cylinderK) = logResponse L G5 bP) :
    a=(N:ℝ)^2/4 ∧ c=(N:ℝ)^2/4 ∧
    a-(Anomaly.fromR_A (Anomaly.adjointDim N) : ℝ) = 1/4 ∧
    c-(Anomaly.fromR_C (Anomaly.adjointDim N) : ℝ) = 1/4 ∧
    ∀ t : ℝ, t≠0 →
      40*c/Real.pi^4 - 2*t^8*FreeWeyl.freeMultipletShear (Anomaly.adjointDim N) t = 10/Real.pi^4 := by
  obtain ⟨a5,c5⟩ := identify_coefficients L G5 h5.ne' a c bS bP sph prod
  have flux := D3_five_newton_factor hg hα hL h10 h5 hr N quantized iib reduced
  have sa : (Anomaly.fromR_A (Anomaly.adjointDim N) : ℝ)=((N:ℝ)^2-1)/4 := by
    exact_mod_cast (Anomaly.exact_su_colour_factor N hN).1
  have sc : (Anomaly.fromR_C (Anomaly.adjointDim N) : ℝ)=((N:ℝ)^2-1)/4 := by
    exact_mod_cast (Anomaly.exact_su_colour_factor N hN).2
  rw [a5,c5,flux,sa,sc]
  refine ⟨rfl,rfl,by ring,by ring,?_⟩
  intro t ht
  rw [FreeWeyl.su_free_CT N hN t ht]
  ring

/-- Exact relative deficit when comparing the finite-rank free SU(N) Weyl
coefficient to the planar Einstein answer. The denominator is actual rank
squared, not the traceful colour dimension silently rounded to SU(N). -/
theorem relative_deficit (N : ℕ) (hN : 0<N) :
    1-(Anomaly.fromR_C (Anomaly.adjointDim N) : ℝ)/((N:ℝ)^2/4) = 1/(N:ℝ)^2 := by
  have sc : (Anomaly.fromR_C (Anomaly.adjointDim N) : ℝ)=((N:ℝ)^2-1)/4 := by
    exact_mod_cast (Anomaly.exact_su_colour_factor N hN).2
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  rw [sc]; field_simp [hn]; ring

#print axioms flux_to_stress
#print axioms relative_deficit
end AdS5CFT4.Gauge.HolographicStress
