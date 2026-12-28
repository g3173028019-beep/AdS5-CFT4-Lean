import AdS5CFT4.Gauge.GLTTTrialDensity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! Actual convergent radial integrals over the whole exterior,
with no omitted cutoff work. The angular/time positive factors
are independent of r and cancel in the Rayleigh quotient. -/
noncomputable section
namespace AdS5CFT4.Gauge.GLTT
open Real MeasureTheory Filter Set
open AdS5CFT4.Moduli.Global
open scoped Topology

theorem invPow_integrable {H:ℝ}(hp:0<H){k:ℕ}(K:1<k):
    IntegrableOn (fun r:ℝ=>1/r^k) (Ioi H):=by
  have h:(-(k:ℝ))< -1:=by exact_mod_cast (show -(k:ℤ)< -1 by omega)
  have F:=integrableOn_Ioi_rpow_of_lt h hp
  apply F.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.rpow_neg (hp.trans hr).le,Real.rpow_natCast,one_div]

theorem invPow_integral {H:ℝ}(hp:0<H){k:ℕ}(K:1<k):
    (∫r in Ioi H,1/r^k)=1/((k-1:ℕ)*(H^(k-1))):=by
  have h:(-(k:ℝ))< -1:=by exact_mod_cast (show -(k:ℤ)< -1 by omega)
  have J:=integral_Ioi_rpow_of_lt h hp
  rw [show (-(k:ℝ)+1)=-((k-1:ℕ):ℝ) by rw [Nat.cast_sub K.le];push_cast;ring,
    Real.rpow_neg hp.le,Real.rpow_natCast] at J
  have E:(∫ r in Ioi H,1/r^k)=∫r in Ioi H,r^(-(k:ℝ)):=by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.rpow_neg (hp.trans hr).le,Real.rpow_natCast,one_div]
  rw [E,J]
  ring

def radialForm(L H m2:ℝ):ℝ:=∫r in Ioi H,shiftedDensity L H r m2
def radialNorm(H:ℝ):ℝ:=∫r in Ioi H,r^3*normH H r

theorem actual_norm_integral {H:ℝ}(hp:0<H):radialNorm H=5*H^4/9:=by
  unfold radialNorm
  have E:(∫r in Ioi H,r^3*normH H r)=∫r in Ioi H,(10/3*H^10)*(1/r^7):=by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [normH_exact]
    unfold psi
    field_simp [(hp.trans hr).ne'] <;>ring
  rw [E,integral_const_mul,invPow_integral hp (by norm_num:1<7)]
  norm_num
  field_simp [hp.ne'];ring

theorem actual_shifted_integral {L H:ℝ}(lp:0<L)(hp:0<H)(m2:ℝ):
    radialForm L H m2= -5*H^2/6+20*H^4/(9*L^2)+5*m2*H^4/9:=by
  unfold radialForm
  let a:=100*H^10
  let b:ℝ:=(280/(3*L^2)+10*m2/3)*H^10
  let c:ℝ:=400*mass L H/3*H^10
  have equal:(∫r in Ioi H,shiftedDensity L H r m2)=
      ∫r in Ioi H,(a*(1/r^9)+b*(1/r^7))-c*(1/r^11):=by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [actual_density_formula lp hp hr]
    dsimp [a,b,c];ring
  have A:IntegrableOn (fun r:ℝ=>a*(1/r^9)) (Ioi H):=(invPow_integrable hp (by norm_num:1<9)).const_mul a
  have B:IntegrableOn (fun r:ℝ=>b*(1/r^7)) (Ioi H):=(invPow_integrable hp (by norm_num:1<7)).const_mul b
  have C:IntegrableOn (fun r:ℝ=>c*(1/r^11)) (Ioi H):=(invPow_integrable hp (by norm_num:1<11)).const_mul c
  have I:=integral_sub (A.add B) C
  simp only [Pi.add_apply] at I
  rw [equal,I,integral_add A B,integral_const_mul,integral_const_mul,integral_const_mul,
    invPow_integral hp (by norm_num:1<9),invPow_integral hp (by norm_num:1<7),invPow_integral hp (by norm_num:1<11)]
  dsimp [a,b,c,mass]
  norm_num
  field_simp [hp.ne',lp.ne'];ring

theorem physical_rayleigh_upper {L H:ℝ}(lp:0<L)(hp:0<H)(m2:ℝ):
    radialForm L H m2/radialNorm H= -3/(2*H^2)+4/L^2+m2:=by
  rw [actual_shifted_integral lp hp,actual_norm_integral hp]
  field_simp [lp.ne',hp.ne'];ring

def kkMass(L:ℝ)(ell:ℕ):ℝ:=(ell:ℝ)*((ell:ℝ)+4)/L^2
theorem actual_KK_negative {L H:ℝ}(lp:0<L)(hp:0<H)(ell:ℕ)
    (bound:H^2/L^2<3/(2*((ell:ℝ)+2)^2)):
    radialForm L H (kkMass L ell)<0:=by
  have N:0<radialNorm H:=by rw [actual_norm_integral hp];positivity
  have Q:=physical_rayleigh_upper lp hp (kkMass L ell)
  have B:(H^2)*((ell:ℝ)+2)^2<3*L^2/2:=by
    have S:0<2*((ell:ℝ)+2)^2:=by positivity
    have T:0<L^2:=by positivity
    rw [div_lt_div_iff₀ T S] at bound
    nlinarith
  have X: -3/(2*H^2)+4/L^2+kkMass L ell=
      (2*H^2*((ell:ℝ)+2)^2-3*L^2)/(2*H^2*L^2):=by unfold kkMass;field_simp [lp.ne',hp.ne'];ring
  have Y:radialForm L H (kkMass L ell)/radialNorm H<0:=by rw [Q,X];exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  simpa using (div_lt_iff₀ N).mp Y
#print axioms actual_norm_integral
#print axioms actual_shifted_integral
#print axioms actual_KK_negative
end AdS5CFT4.Gauge.GLTT
