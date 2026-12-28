import AdS5CFT4.Gauge.FLRWConformalWave
import AdS5CFT4.Gauge.RNDiracClifford
/-! Genuine orthonormal coframe and Cartan spin connection for the
independently verified flat FLRW metric. Four physical tangent
labels are 0=t,1,2,3. The old gamma matrices are reused strictly
as Clifford algebra, with the Lorentz direction explicitly relabeled;
no RN curvature or electric field is imported physically. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW.Dirac
open Matrix
open scoped BigOperators
open AdS5CFT4.Gauge.FLRW
open AdS5CFT4.Gauge.IIBLinear (shift)

def signature(i:Ix4):ℝ:=if i=0 then -1 else 1
def scale(a:ℝ)(i:Ix4):ℝ:=if i=0 then 1 else a
def frame(a:ℝ)(i j:Ix4):ℝ:=if i=j then scale a i else 0
def invFrame(a:ℝ)(i j:Ix4):ℝ:=if i=j then (scale a i)⁻¹ else 0

theorem true_frame_metric(a:ℝ→ℝ)(x:X4)(i j:Ix4):
    (∑k:Ix4,signature k*frame (a (x 0)) k i*frame (a (x 0)) k j)=frwMetric a x i j:=by
  fin_cases i <;>fin_cases j <;>norm_num [Fin.sum_univ_succ,signature,frame,scale,frwMetric,
    AdS5CFT4.Gauge.IIBLinear.GL.Static.diagField,frwDiag,Matrix.diagonal_apply] <;>ring

theorem true_frame_inverse {a:ℝ}(an:a≠0)(i j:Ix4):
    (∑k:Ix4,frame a i k*invFrame a k j)=if i=j then 1 else 0:=by
  fin_cases i <;>fin_cases j <;>norm_num [Fin.sum_univ_succ,frame,scale,invFrame,an]

def frameJet(v:ℝ)(ν i μ:Ix4):ℝ:=if ν=0∧i=μ∧i≠0 then v else 0
theorem actual_frame_jet {a:ℝ→ℝ}{x:X4}{v:ℝ}(da:HasDerivAt a v (x 0))(ν i μ:Ix4):
    scalarPart (fun y=>frame (a (y 0)) i μ) x ν=frameJet v ν i μ:=by
  have A:HasDerivAt a v (x 0+0):=by simpa using da
  have D:deriv (fun t=>a (x 0+t)) 0=v:=(A.comp_const_add (x 0) 0).deriv
  fin_cases ν <;>fin_cases i <;>fin_cases μ <;>
    norm_num [scalarPart,AdS5CFT4.Gauge.IIBLinear.shift,frame,scale,frameJet,D]

def omega(v:ℝ)(μ i j:Ix4):ℝ:=
    if μ≠0∧i=μ∧j=0 then v else if μ≠0∧i=0∧j=μ then -v else 0
theorem metric_compatible(v:ℝ)(μ i j:Ix4):omega v μ i j+omega v μ j i=0:=by
  fin_cases μ <;>fin_cases i <;>fin_cases j <;>norm_num [omega]

theorem actual_torsion_free {a:ℝ→ℝ}{x:X4}{v:ℝ}(da:HasDerivAt a v (x 0))(ν i μ:Ix4):
    scalarPart (fun y=>frame (a (y 0)) i μ) x ν-
      scalarPart (fun y=>frame (a (y 0)) i ν) x μ+
      ∑j:Ix4,signature i*(omega v ν i j*frame (a (x 0)) j μ-
        omega v μ i j*frame (a (x 0)) j ν)=0:=by
  rw [actual_frame_jet da,actual_frame_jet da]
  fin_cases ν <;>fin_cases i <;>fin_cases μ <;>
    norm_num [Fin.sum_univ_succ,frameJet,omega,frame,scale,signature]

open AdS5CFT4.SUSY.SchurKK (Mat Spin)
def oldLabel:Ix4→Fin 5:=![4,1,2,3]
def gamma(i:Ix4):Mat:=AdS5CFT4.Gauge.RNDirac.gamma (oldLabel i)

theorem gamma_square(i:Ix4):gamma i*gamma i=(signature i:ℂ)•(1:Mat):=by
  unfold gamma
  rw [AdS5CFT4.Gauge.RNDirac.gamma_square]
  fin_cases i <;>norm_num [oldLabel,signature,AdS5CFT4.Gauge.RNDirac.eta]

theorem gamma_anti {i j:Ix4}(h:i≠j):gamma i*gamma j= -(gamma j*gamma i):=by
  apply AdS5CFT4.Gauge.RNDirac.gamma_anti
  fin_cases i <;>fin_cases j <;>simp [oldLabel] at h ⊢

def spinConnection(v:ℝ)(μ:Ix4):Mat:=
  (1/4:ℂ)•(∑i:Ix4,∑j:Ix4,(omega v μ i j:ℂ)•(gamma i*gamma j))

theorem actual_spin_connection(v:ℝ)(μ:Ix4):
    spinConnection v μ=if μ=0 then 0 else
      ((v:ℂ)/4)•(gamma μ*gamma 0-gamma 0*gamma μ):=by
  fin_cases μ <;>simp [spinConnection,omega,Fin.sum_univ_succ,smul_smul,smul_sub] <;>module

theorem actual_spin_contract(v:ℝ)(μ:Ix4):
    gamma μ*spinConnection v μ=if μ=0 then 0 else ((v:ℂ)/2)•gamma 0:=by
  rw [actual_spin_connection]
  split_ifs with h
  · simp
  · rw [Matrix.mul_smul,mul_sub]
    have Q:gamma μ*gamma μ=1:=by rw [gamma_square];simp [signature,h]
    have A:gamma μ*(gamma μ*gamma 0)=gamma 0:=by rw [←mul_assoc,Q,one_mul]
    have B:gamma μ*(gamma 0*gamma μ)= -gamma 0:=by
      rw [gamma_anti (Ne.symm h),mul_neg,←mul_assoc,Q,one_mul]
    rw [A,B]
    module

def contractedConnection(a v:ℝ):Mat:=
  ∑μ:Ix4,(invFrame a μ μ:ℂ)•(gamma μ*spinConnection v μ)

theorem actual_contracted_connection {a:ℝ}(an:a≠0)(v:ℝ):
    contractedConnection a v=(3*(v:ℂ)/(2*(a:ℂ)))•gamma 0:=by
  unfold contractedConnection
  simp_rw [actual_spin_contract]
  norm_num [Fin.sum_univ_succ,invFrame,scale,smul_smul]
  have N:(a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr an
  have E:((a:ℂ)⁻¹)*((v:ℂ)/2)=(v:ℂ)/(2*(a:ℂ)):=by push_cast;field_simp [N]
  rw [E]
  have K:(3:Mat)*gamma 0=(3:ℂ)•gamma 0:=by
    rw [show (3:Mat)=1+1+1 by norm_num,add_mul,add_mul,one_mul]
    module
  rw [K,smul_smul]
  congr 1
  ring

#print axioms true_frame_metric
#print axioms true_frame_inverse
#print axioms actual_torsion_free
#print axioms actual_contracted_connection
end AdS5CFT4.Gauge.FLRW.Dirac
