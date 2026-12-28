import AdS5CFT4.Gauge.KIScalarAllPotential
/-! Compact form of the same improved positive factor, as
one literal S-deformation of the original Schrödinger master.
This is the direct publishable operator formula equivalent
to the canonical transform used for the physical endpoints. -/
noncomputable section
namespace AdS5CFT4.Gauge.KIAll
open Real
def improvedS(m u:ℝ):ℝ:=S m u+black u*dv m u/v m u
def improvedSd(m u:ℝ):ℝ:=Sd m u+(df u*dv m u+black u*(m/2))/v m u-
    black u*dv m u^2/v m u^2
theorem improvedS_jet {m u:ℝ}(hm:0<m)(hu:0<u):
    HasDerivAt (improvedS m) (improvedSd m u) u:=by
  have A:=((black_jet u).fun_mul (dv_jet m u)).div (v_jet m u) (v_pos hm u).ne'
  apply ((S_jet hm hu).add A).congr_deriv
  unfold improvedSd
  field_simp [(v_pos hm u).ne']
  ring
theorem actual_improved_potential {m u:ℝ}(hm:0<m)(hu:0<u):
    potential m u-black u*improvedSd m u-improvedS m u^2=
      black u*m*u^2*(m^2+10*m*u^2+24*u^4+16)/(H m u*(4+m*u^2)):=by
  have N:H m u≠0:=(H_pos hm).ne'
  have V:v m u≠0:=(v_pos hm u).ne'
  have E:4+m*u^2=4*v m u:=by unfold v;ring
  rw [E]
  unfold improvedSd improvedS potential polynomial x y S Sd g dg dv
  field_simp [N,V,hu.ne']
  unfold H v black df
  ring
#print axioms improvedS_jet
#print axioms actual_improved_potential
end AdS5CFT4.Gauge.KIAll
