import AdS5CFT4.Gauge.DilatinoPoleFrame
/-! Direct original spin connection contraction in the regular EF
frame; actual radial rescaling removes all three spatial warp
terms. Fourier frequency/momentum may be complex. -/
noncomputable section
namespace AdS5CFT4.Gauge.DilatinoPole
open Real Matrix Complex AdS5CFT4.SUSY.SchurKK
open RNDirac (Ix gamma)
open AdS5CFT4.Moduli.Black (lapse lapseD)
open ThermalDilatino (radial_sq time_sq)
def Γv:Mat:=gamma 0+gamma 4
def Γr(f:ℝ):Mat:=(a f:ℂ) • gamma 0-(b f:ℂ) • gamma 4
def curved(L f r:ℝ)(μ:Ix):Mat:=∑i:Ix,(invFrame L f r i μ:ℂ) • gamma i
def spinConn(L f D:ℝ)(μ:Ix):Mat:=
    (1/4:ℂ) • ∑i:Ix,∑j:Ix,(conn L f D μ i j:ℂ) • (gamma i*gamma j)
def contracted(L f r D:ℝ):Mat:=∑μ:Ix,curved L f r μ*spinConn L f D μ
theorem true_curved (L f r:ℝ)(μ:Ix):curved L f r μ=
    if μ=0 then Γr f else if μ=4 then Γv else (L/r:ℂ) • gamma μ:=by
  fin_cases μ <;> norm_num [curved,invFrame,Γr,Γv,Fin.sum_univ_succ] <;>module
theorem true_spin_conn (L f D:ℝ)(μ:Ix):spinConn L f D μ=
    if μ=0 then 0 else if μ=4 then (-(D:ℂ)/4) • (gamma 4*gamma 0)
    else ((a f:ℂ)/(2*(L:ℂ))) • (gamma μ*gamma 0)-
         ((b f:ℂ)/(2*(L:ℂ))) • (gamma μ*gamma 4):=by
  have r1:gamma 0*gamma 1= -(gamma 1*gamma 0):=RNDirac.gamma_anti (by decide)
  have r2:gamma 0*gamma 2= -(gamma 2*gamma 0):=RNDirac.gamma_anti (by decide)
  have r3:gamma 0*gamma 3= -(gamma 3*gamma 0):=RNDirac.gamma_anti (by decide)
  have t1:gamma 4*gamma 1= -(gamma 1*gamma 4):=RNDirac.gamma_anti (by decide)
  have t2:gamma 4*gamma 2= -(gamma 2*gamma 4):=RNDirac.gamma_anti (by decide)
  have t3:gamma 4*gamma 3= -(gamma 3*gamma 4):=RNDirac.gamma_anti (by decide)
  have rt:gamma 0*gamma 4= -(gamma 4*gamma 0):=RNDirac.gamma_anti (by decide)
  fin_cases μ <;>
    norm_num [spinConn,conn,Fin.sum_univ_succ,rt,r1,r2,r3,t1,t2,t3,smul_smul] <;>
    push_cast <;>module
theorem pair_contract {i j:Ix}(h:i≠j):
    gamma i*(gamma i*gamma j)=(RNDirac.eta i:ℂ) • gamma j:=by
  rw [←mul_assoc,RNDirac.gamma_square,smul_mul_assoc,one_mul]
theorem time_contract:Γv*(gamma 4*gamma 0)= -Γv:=by
  have C:gamma 0*gamma 4= -(gamma 4*gamma 0):=RNDirac.gamma_anti (by decide)
  unfold Γv
  rw [add_mul,←mul_assoc,C,neg_mul,mul_assoc,radial_sq,mul_one,←mul_assoc,time_sq,neg_mul,one_mul]
  module
theorem actual_contract {L r:ℝ}(hl:0<L)(hr:0<r)(f D:ℝ):
    contracted L f r D=((D:ℂ)/4) • Γv+(3/(2*(r:ℂ))) • Γr f:=by
  unfold contracted
  simp_rw [true_curved,true_spin_conn]
  norm_num [Fin.sum_univ_succ,mul_sub,mul_smul_comm,smul_mul_assoc,smul_smul,time_contract,
    pair_contract (by decide:(1:Ix)≠0),pair_contract (by decide:(2:Ix)≠0),pair_contract (by decide:(3:Ix)≠0),
    pair_contract (by decide:(1:Ix)≠4),pair_contract (by decide:(2:Ix)≠4),pair_contract (by decide:(3:Ix)≠4),RNDirac.eta,Γr]
  have L0:(L:ℂ)≠0:=ofReal_ne_zero.mpr hl.ne'
  have r0:(r:ℂ)≠0:=ofReal_ne_zero.mpr hr.ne'
  have ca:((a f:ℂ)/(2*(L:ℂ)))*((L:ℂ)/(r:ℂ))=(a f:ℂ)/(2*(r:ℂ)):=by field_simp [L0,r0]
  have cb:((b f:ℂ)/(2*(L:ℂ)))*((L:ℂ)/(r:ℂ))=(b f:ℂ)/(2*(r:ℂ)):=by field_simp [L0,r0]
  simp_rw [ca,cb]
  module

def raw(L f r D m:ℝ)(ω k:ℂ)(ψ d:Spin→ℂ):Spin→ℂ:=
    curved L f r 0*ᵥd+contracted L f r D*ᵥψ+
    (-I*ω) • (curved L f r 4*ᵥψ)+(I*k) • (curved L f r 1*ᵥψ)-(m:ℂ) • ψ
def reduced(L f r D m:ℝ)(ω k:ℂ)(ψ d:Spin→ℂ):Spin→ℂ:=
    Γr f*ᵥd+((D:ℂ)/4-I*ω) • (Γv*ᵥψ)+
      (I*k*(L:ℂ)/(r:ℂ)) • (gamma 1*ᵥψ)-(m:ℂ) • ψ
def amp(L r:ℝ):ℝ:=ThermalDilatino.outer L r
theorem actual_rescale_jet {L r:ℝ}(hl:0<L)(hr:0<r):
    HasDerivAt (amp L) (-3/(2*r)*amp L r) r:=ThermalDilatino.outer_jet hl hr
theorem actual_reduced {L r:ℝ}(hl:0<L)(hr:0<r)(f D m:ℝ)(ω k:ℂ)
    (ψ d:Spin→ℂ):
    raw L f r D m ω k ((amp L r:ℂ) • ψ)
      (((-3/(2*r)*amp L r:ℝ):ℂ) • ψ+(amp L r:ℂ) • d)=
      (amp L r:ℂ) • reduced L f r D m ω k ψ d:=by
  unfold raw reduced
  rw [actual_contract hl hr]
  simp only [true_curved]
  norm_num
  simp only [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.add_mulVec,Matrix.smul_mulVec,smul_add,smul_sub,smul_smul]
  push_cast
  module
#print axioms true_spin_conn
#print axioms actual_contract
#print axioms actual_reduced
end AdS5CFT4.Gauge.DilatinoPole
