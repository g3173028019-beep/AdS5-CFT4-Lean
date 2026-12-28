import AdS5CFT4.Gauge.STUDCPhysical
import AdS5CFT4.Gauge.VectorShearKillingForm
/-! General homogeneous dynamically coupled STU vector with a single
nonzero electric field and transverse Killing fibre in radial gauge.
Use literal raised field, metric volume and independently checked
generic Killing-form horizontal projection. In contrast to the earlier
stationary n·E=0 projected system, keep the momentum constraint of a
nonzero frequency and only then set frequency→0. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCritical
open Real AdS5CFT4.Gauge
open scoped BigOperators
abbrev Ix:=STUDC.Ix
def fluxD(Z c x a:ℝ):ℝ:=Z*x*sqrt x*a/c
def fluxH(Z x:ℝ):ℝ:=Z*sqrt x
def gravCoeff(c x:ℝ):ℝ:=x^2*sqrt x/c
def radialRow(Z f c x a V B D:ℝ):ℝ:=fluxH Z x*(D+f*B/c)+fluxD Z c x a*V
def actualR(Z f c x a V B D e:ℝ):ℝ:=
    Z*sqrt (-(STUDC.metric f c x V 0 e).det)*STUDC.raise f c x V 0 a (-D) B e 1 2
def actualV(Z f c x a V B D e:ℝ):ℝ:=
    Z*sqrt (-(STUDC.metric f c x V 0 e).det)*STUDC.raise f c x V 0 a (-D) B e 0 2
def mixedMatter(Z f c x a V B D e:ℝ):ℝ:=
    Z*(∑j:Ix,STUDC.raise f c x V 0 a (-D) B e 1 j*STUDC.field a (-D) B e 2 j)
theorem literal_rows {Z f c x a V B D:ℝ}(hc:0<c)(hx:0<x):
    HasDerivAt (actualR Z f c x a V B D) (radialRow Z f c x a V B D) 0∧
    HasDerivAt (actualV Z f c x a V B D) (fluxH Z x*B) 0:=by
  have Vrow(e:ℝ):STUDC.raise f c x V 0 a (-D) B e 0 2=e*B/(c*x):=by
    obtain ⟨v0,v1,v2,v3,v4⟩:=STUDC.inverse_row_v f c x V 0 e
    obtain ⟨y0,y1,y2,y3,y4⟩:=STUDC.inverse_row_y f c x V 0 e
    simp [STUDC.raise,STUDC.field,Fin.sum_univ_succ,v0,v1,v2,v3,v4,y0,y1,y2,y3,y4]
    ring
  constructor
  · have RAW(e:ℝ):actualR Z f c x a V B D e=e*radialRow Z f c x a V B D-e^3*(Z*STUDC.volume c x*V^2*B/c^2):=by
      unfold actualR
      rw [STUDC.actual_volume f c x V 0 e hc hx,STUDC.actual_raised_ry]
      unfold radialRow fluxH fluxD STUDC.volume
      field_simp [hc.ne',hx.ne'] <;>ring
    rw [show actualR Z f c x a V B D=(fun e=>e*radialRow Z f c x a V B D-e^3*(Z*STUDC.volume c x*V^2*B/c^2)) from funext RAW]
    apply (((hasDerivAt_id' (0:ℝ)).mul_const (radialRow Z f c x a V B D)).sub
      ((hasDerivAt_pow 3 0).mul_const (Z*STUDC.volume c x*V^2*B/c^2))).congr_deriv
    norm_num
  · have RAW(e:ℝ):actualV Z f c x a V B D e=e*(fluxH Z x*B):=by
      unfold actualV
      rw [STUDC.actual_volume f c x V 0 e hc hx,Vrow]
      unfold fluxH STUDC.volume
      field_simp [hc.ne',hx.ne'] <;>ring
    rw [show actualV Z f c x a V B D=(fun e=>e*(fluxH Z x*B)) from funext RAW]
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const (fluxH Z x*B)
theorem literal_matter_source(Z f c x a V B D:ℝ):
    HasDerivAt (mixedMatter Z f c x a V B D) (Z*a*D/c^2) 0:=by
  have F(e:ℝ):STUDC.raise f c x V 0 a (-D) B e 1 1=0:=by
    obtain ⟨r0,r1,r2,r3,r4⟩:=STUDC.inverse_row_r f c x V 0 e
    simp [STUDC.raise,STUDC.field,Fin.sum_univ_succ,r0,r1,r2,r3,r4]
    ring
  have M(e:ℝ):mixedMatter Z f c x a V B D e=e*(Z*a*D/c^2)-e^3*(Z*V*B*D/c^2):=by
    unfold mixedMatter
    norm_num [STUDC.field,Fin.sum_univ_succ,F]
    rw [STUDC.actual_raised_rv]
    ring
  rw [show mixedMatter Z f c x a V B D=(fun e=>e*(Z*a*D/c^2)-e^3*(Z*V*B*D/c^2)) from funext M]
  apply (((hasDerivAt_id' (0:ℝ)).mul_const (Z*a*D/c^2)).sub
    ((hasDerivAt_pow 3 0).mul_const (Z*V*B*D/c^2))).congr_deriv
  norm_num
def baseInv(f c x:ℝ):VectorKomar.Metric (Fin 4):=fun i j=>STUDC.baseInverse f c x (![0,1,3,4] i) (![0,1,3,4] j)
def baseCurl(Vd:ℝ):VectorKomar.Metric (Fin 4):=![![0,-Vd,0,0],![Vd,0,0,0],![0,0,0,0],![0,0,0,0]]
def komarDensity(f c x Vd:ℝ):ℝ:=
    STUDC.volume c x*x*(∑i:Fin 4,baseInv f c x 0 i*∑j:Fin 4,baseInv f c x 1 j*baseCurl Vd i j)
theorem actual_komar_density {f c x Vd:ℝ}(hc:0<c):
    komarDensity f c x Vd=gravCoeff c x*Vd:=by
  unfold komarDensity baseInv baseCurl gravCoeff STUDC.volume
  norm_num [STUDC.baseInverse,Fin.sum_univ_succ]
  field_simp [hc.ne']
  <;>ring
/-- The geometric Killing identity div(dK)=-2R·K is reused from
VectorShearKomar; scalar gradients/trace/cosmological terms vanish
in the raised r,y component. Einstein-Maxwell-CS coefficients are
the consistent STU physical input. Thus for mode time derivative
s≠0, the constraint given by the literal Komar and matter rows
reduces to the following radial relation. -/
theorem true_nonstatic_constraint {Z c x a s A Vd:ℝ}(hc:0<c)(hx:0<x)(hs:s≠0):
    s*gravCoeff c x*Vd= -fluxD Z c x a*(s*A) ↔ Vd= -(Z*a/x)*A:=by
  unfold gravCoeff fluxD
  have X:sqrt x≠0:=(sqrt_pos.mpr hx).ne'
  constructor
  · intro H
    field_simp [hc.ne',hx.ne',X,hs] at H ⊢
    linear_combination H
  · rintro rfl
    field_simp [hc.ne',hx.ne']
    <;>ring
#print axioms literal_rows
#print axioms literal_matter_source
#print axioms actual_komar_density
#print axioms true_nonstatic_constraint
end AdS5CFT4.Gauge.STUCritical
