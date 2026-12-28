import AdS5CFT4.Localization.BaryonVertex
import AdS5CFT4.Moduli.ThermalSchwingerGeometry
/-! Finite-temperature continuation of the actual whole-S5 D5
vertex with uniform cancellation of the RR tadpole by F1 endpoints.
The D5 is held at one exterior radial location with no remaining
electric flux in this smeared branch. The fully deformed localized
D5 cusp is a different problem. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalBaryon
open Real Matrix MeasureTheory Set ThermalSchwinger
open AdS5CFT4.Localization.BaryonVertex
open scoped Interval

def blackWorld(P:Params)(r:ℝ)(E:Fin 5→D3Transverse):
    Matrix (Fin 1⊕Fin 5) (Fin 1⊕Fin 5) ℝ:=
  Matrix.fromBlocks (Matrix.of (fun _ _=>-(b P r*f P r))) 0 0 (P.L^2•tangentGram E)

theorem black_det(P:Params)(r:ℝ)(E:Fin 5→D3Transverse)(O:tangentGram E=1):
    (blackWorld P r E).det= -(b P r*f P r)*P.L^10:=by
  unfold blackWorld
  rw [O,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fin_one,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin]
  simp only [Matrix.of_apply];ring

theorem black_density(P:Params){r:ℝ}(hr:P.H<r)(E:Fin 5→D3Transverse)(O:tangentGram E=1):
    sqrt (-(blackWorld P r E).det)=P.L^4*r*sqrt (f P r):=by
  rw [black_det _ _ _ O]
  have rp:=radius_pos P hr
  have fp:=fPos P hr
  rw [show -(-(b P r*f P r)*P.L^10)=(P.L^4*r)^2*f P r by
    unfold b; field_simp [P.Lp.ne'] <;> ring,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity [P.Lp,rp])]

def vertexMass(P:Params)(gs α r:ℝ):ℝ:=
  ∫ω:FiveSphere,tension5 gs α*(P.L^4*r*sqrt (f P r)) ∂sphereMeasure

theorem normalized_mass(P:Params)(gs α r:ℝ)(G:0<gs)(A:0<α)(N:ℕ)
    (flux:P.L^4=4*π*gs*N*α^2):
    vertexMass P gs α r=(N:ℝ)*tension1 α/4*(r*sqrt (f P r)):=by
  unfold vertexMass
  rw [integral_const,smul_eq_mul,fiveSphere_area]
  unfold tension5 mu5 tension1
  rw [flux]
  field_simp [G.ne',A.ne',pi_ne_zero] <;>ring

def redshift(P:Params)(r:ℝ):ℝ:=r*sqrt (f P r)
def ratio(P:Params)(r:ℝ):ℝ:=P.H^4/r^4
def forceFactor(P:Params)(r:ℝ):ℝ:=(1+ratio P r)/sqrt (1-ratio P r)

theorem redshift_deriv(P:Params){r:ℝ}(hr:P.H<r):
    HasDerivAt (redshift P) (forceFactor P r) r:=by
  have rp:=radius_pos P hr
  have fp:=fPos P hr
  have R:=hasDerivAt_id' r
  have F:HasDerivAt (f P) (4*P.H^4/r^5) r:=by
    unfold f
    have J:=((hasDerivAt_const r (P.H^4)).fun_div (R.pow 4) (pow_ne_zero _ rp.ne')).const_sub 1
    apply J.congr_deriv
    simp only [Pi.pow_apply, id_eq]
    field_simp [rp.ne'] <;>ring
  have C:HasDerivAt (redshift P) _ r:=R.fun_mul (F.sqrt fp.ne')
  apply C.congr_deriv
  unfold forceFactor ratio
  simp only [one_mul]
  change sqrt (f P r)+r*(4*P.H^4/r^5/(2*sqrt (f P r)))=_
  change 1-P.H^4/r^4>0 at fp
  have S:0<sqrt (1-P.H^4/r^4):=sqrt_pos.mpr fp
  unfold f
  let s:=sqrt (1-P.H^4/r^4)
  have S2:s^2=1-P.H^4/r^4:=sq_sqrt fp.le
  have sn:s≠0:=S.ne'
  change s+r*(4*P.H^4/r^5/(2*s))=(1+P.H^4/r^4)/s
  apply (mul_right_inj' sn).1
  calc
    _=s^2+2*P.H^4/r^4:=by field_simp [rp.ne',sn] <;>ring
    _=_:=by rw [S2]; field_simp [rp.ne',sn] <;>ring

theorem mass_deriv(P:Params)(gs α:ℝ)(G:0<gs)(A:0<α)(N:ℕ)
    (flux:P.L^4=4*π*gs*N*α^2){r:ℝ}(hr:P.H<r):
    HasDerivAt (vertexMass P gs α) ((N:ℝ)*tension1 α/4*forceFactor P r) r:=by
  have E:vertexMass P gs α=fun r=>(N:ℝ)*tension1 α/4*redshift P r:=by
    funext r;exact normalized_mass P gs α r G A N flux
  rw [E]
  exact (redshift_deriv P hr).const_mul _

#print axioms black_density
#print axioms normalized_mass
#print axioms mass_deriv
end AdS5CFT4.Moduli.ThermalBaryon
