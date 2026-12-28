import AdS5CFT4.Gauge.TensorMomentumGeometry
import AdS5CFT4.Gauge.HotShearAction
/-! The original spatially modulated tensor Einstein-Hilbert action.
The base now contains the unchanged third boundary direction.
All base derivative contractions are unchanged and the actual change
of its last ΓΓ term is −∂φ_a∂φ_b/2. The transverse fibre trace remains
unchanged. Hence the action contains the genuine spatial gradient;
the canonical radial momentum has the same normalization as k=0. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open AdS5CFT4.Moduli.Black AdS5CFT4.Gauge.HotShear
open Ix Real
def unshapeZ (P:JetZ):JetZ:=⟨unshape P.toJet,0,0⟩
def baseZ (a:Fin 3):Ix:=![v,r,x 2] a
def gradZ (P:JetZ) (a:Fin 3):ℝ:=![P.v1,P.r1,P.z1] a
theorem fixed_base_Z (P:JetZ) (hL:0<P.L) (hr:0<P.r) (a b:Fin 3) (i:Ix):
    zConnection P i (baseZ a) (baseZ b)=zConnection (unshapeZ P) i (baseZ a) (baseZ b):=by
  rw [z_connection P hL hr,z_connection (unshapeZ P) hL hr]
  fin_cases a <;>fin_cases b <;>cases i <;>
    simp [baseZ,zCorrection,symb,unshapeZ,unshape,uz,ur,uv,σ,spaceG]
  all_goals (try split_ifs) <;>subst_vars <;>simp_all [σ] <;>ring
theorem trace_connection_Z (P:JetZ) (hL:0<P.L) (hr:0<P.r) (i:Ix):
    (sum5 fun j=>zConnection P j i j)=(if i=r then 3/P.r else 0):=by
  simp only [z_connection P hL hr]
  cases i with
  | v => norm_num [sum5,Fin.sum_univ_three,zCorrection,symb,uz,uv,ur,σ];ring
  | r => norm_num [sum5,Fin.sum_univ_three,zCorrection,symb,uz,uv,ur,σ];ring
  | x i => fin_cases i <;>norm_num [sum5,Fin.sum_univ_three,zCorrection,symb,uz,uv,ur,σ] <;>ring
def gammaLastZ (P:JetZ) (a b:Ix):ℝ:=
  sum5 fun i=>sum5 fun j=>zConnection P j a i*zConnection P i b j
/-- Actual tensor base quadratic term for all v,r,z contractions. -/
theorem base_quadratic_Z (P:JetZ) (hL:0<P.L) (hr:0<P.r) (a b:Fin 3):
    -(gammaLastZ P (baseZ a) (baseZ b)-gammaLastZ (unshapeZ P) (baseZ a) (baseZ b))=
      -gradZ P a*gradZ P b/2:=by
  have ng (l:Fin 3):spaceG P.toJet l≠0:=by unfold spaceG;positivity
  unfold gammaLastZ
  simp only [z_connection P hL hr,z_connection (unshapeZ P) hL hr]
  fin_cases a <;>fin_cases b <;>norm_num [baseZ,gradZ,zCorrection,symb,sum5,Fin.sum_univ_three,uz,uv,ur,σ,unshapeZ,unshape] <;>field_simp [ng] <;>try ring
  all_goals norm_num [spaceG,σ] <;>ring
theorem transverse_trace_fixed (P:JetZ) (hL:0<P.L) (hr:0<P.r):
    zFibreRic P 0+zFibreRic P 1=zFibreRic (unshapeZ P) 0+zFibreRic (unshapeZ P) 1:=by
  have A:=transverse_ricci P hL hr 0
  have B:=transverse_ricci P hL hr 1
  have D:=transverse_ricci (unshapeZ P) hL hr 0
  have E:=transverse_ricci (unshapeZ P) hL hr 1
  norm_num at A B D E
  simp only [A,B,D,E,fibre_ricci P.toJet hL hr,fibre_ricci (unshapeZ P).toJet hL hr]
  norm_num [uzz,uvr,ur,urr,uv,unshapeZ,unshape,σ];ring
/-- Actual scalar-curvature change: base trace with inverse EF and z
components, plus the independent two transverse fibre contractions. -/
def scalarChangeZ (P:JetZ):ℝ:=
  -2*(gammaLastZ P v r-gammaLastZ (unshapeZ P) v r)-
  P.F*(gammaLastZ P r r-gammaLastZ (unshapeZ P) r r)-
  (spaceG P.toJet 2)⁻¹*(gammaLastZ P (x 2) (x 2)-gammaLastZ (unshapeZ P) (x 2) (x 2))+
  (zFibreRic P 0+zFibreRic P 1-zFibreRic (unshapeZ P) 0-zFibreRic (unshapeZ P) 1)
theorem scalar_change_Z (P:JetZ) (hL:0<P.L) (hr:0<P.r):
    scalarChangeZ P=-(2*P.v1*P.r1+P.F*P.r1^2+(P.L/P.r)^2*P.z1^2)/2:=by
  have A:=base_quadratic_Z P hL hr 0 1
  have B:=base_quadratic_Z P hL hr 1 1
  have C:=base_quadratic_Z P hL hr 2 2
  norm_num [baseZ,gradZ] at A B C
  have D:=transverse_trace_fixed P hL hr
  have G:(spaceG P.toJet 2)⁻¹=(P.L/P.r)^2:=by norm_num [spaceG,σ];field_simp [hL.ne',hr.ne'] <;>ring
  unfold scalarChangeZ;rw [G]
  linear_combination 2*A+P.F*B+(P.L/P.r)^2*C+D
def densityZ (G:ℝ) (P:JetZ):ℝ:=
  √(-((metricBlock P.toJet).det))/(16*π*G)*scalarChangeZ P
theorem action_exact {G:ℝ} (P:JetZ) (hL:0<P.L) (hr:0<P.r):
    densityZ G P= -area P.L P.r/(32*π*G)*
      (2*P.v1*P.r1+P.F*P.r1^2+(P.L/P.r)^2*P.z1^2):=by
  unfold densityZ;rw [volume_det P.toJet hL hr,scalar_change_Z P hL hr]
  ring
#print axioms fixed_base_Z
#print axioms trace_connection_Z
#print axioms action_exact
end AdS5CFT4.Gauge.TensorMomentum

