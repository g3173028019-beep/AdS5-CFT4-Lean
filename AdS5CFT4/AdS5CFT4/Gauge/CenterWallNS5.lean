import AdS5CFT4.Moduli.D3BlackThermal

/-! The selected strongly coupled wall is the S-dual spatial fivebrane
probe at the actual black D3 horizon. The S-dual DBI/WZ prescription,
charge quantization and analytic continuation of the dissolved D1 field
are physical inputs. The previously proved D5 angular Legendre minimum
(Latitude.saddle_tension) is the shared angular variational input, NOT
reproved here; the new spatial plane normalization is independent. -/
noncomputable section
namespace AdS5CFT4.Gauge.CenterWall
open Real Set Matrix
open AdS5CFT4.Moduli.Black

def spatialPull (L H r:ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => metric L r (lapse L H r) (.x i.castSucc) (.x j.castSucc)

def planeArea (L H r:ℝ) : ℝ := sqrt (spatialPull L H r).det

theorem spatial_actual (L H r:ℝ) :
    spatialPull L H r = (r^2/L^2) • (1:Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spatialPull,metric,Matrix.one_apply,Matrix.smul_apply]

theorem actual_area {L H r:ℝ} (hL:0<L) (hr:0<r) :
    planeArea L H r = r^2/L^2 := by
  rw [planeArea,spatial_actual,Matrix.det_smul,Fintype.card_fin,Matrix.det_one,mul_one,
    sqrt_sq (by positivity)]

def ns5Tension (gs α:ℝ) : ℝ := 1/((2*π)^5*gs^2*α^3)

def spatialRouthian (gs α L H r angularCost fourArea:ℝ) : ℝ :=
  ns5Tension gs α*L^4*fourArea*planeArea L H r*angularCost

theorem horizon_minimum {gs α L H cost area r:ℝ} (hg:0<gs) (ha:0<α)
    (hL:0<L) (hH:0<H) (hc:0≤cost) (harea:0≤area) (hr:H≤r) :
    spatialRouthian gs α L H H cost area ≤ spatialRouthian gs α L H r cost area := by
  have rpos:=hH.trans_le hr
  rw [spatialRouthian,spatialRouthian,actual_area hL hH,actual_area hL rpos]
  gcongr
  unfold ns5Tension; positivity

/-- The angular minimum and filling are imported as equalities from
the already checked D5 fixed-displacement calculation; S-duality is
the physical input identifying the NS5 normalized angular problem. -/
theorem absolute_NS5 {gs α L H r lam θ cost area:ℝ}
    (hg:0<gs) (ha:0<α) (hL:0<L) (hH:0<H) (hr:0<r)
    (N:ℕ) (hN:0<N)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (hl:lam=4*π*gs*N)
    (angle:cost=sin θ^3) (vol:area=8*π^2/3) :
    spatialRouthian gs α L H H cost area =
      4*π*(N:ℝ)^2*(hawkingT L H)^2/(3*sqrt lam)*sin θ^3 := by
  have rad := (AdS5CFT4.Moduli.quantized_flux_iff_charge hg hr 1 (L^4) N).mp flux
  have hn:(0:ℝ)<N:=by exact_mod_cast hN
  have hlp:0<lam:=by rw [hl];positivity
  have g : sqrt lam=L^2/α:=by
    apply (sqrt_eq_iff_eq_sq hlp.le (by positivity)).mpr
    rw [div_pow]
    field_simp
    rw [hl]
    linarith
  rw [spatialRouthian,actual_area hL hH,angle,vol,ns5Tension,hawkingT,g]
  have rad2 : L^8 = (4*π*gs*N*α^2)^2 := by rw [show L^8=(L^4)^2 by ring,rad]
  field_simp
  linear_combination (norm:=ring_nf) (8*sin θ^3)*rad2

#print axioms actual_area
#print axioms horizon_minimum
#print axioms absolute_NS5
end AdS5CFT4.Gauge.CenterWall
