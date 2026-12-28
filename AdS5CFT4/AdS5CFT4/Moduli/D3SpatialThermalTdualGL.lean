import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.D3SpatialThermalTdualGL
open Real Finset Matrix
open scoped BigOperators
/-- Actual horizon string-frame spatial block for near-horizon black D3 on
R²×S¹_spatial×S5; a=r_h/L, b=R*r_h/L; Buscher along periodic theta, no B. -/
def horizon(a b L:ℝ):Matrix (Fin 8) (Fin 8) ℝ:=diagonal fun i=>if i.val<2 then a^2 else if i.val=2 then b^2 else L^2
lemma actual_det(a b L:ℝ):(horizon a b L).det=(a^2*b*L^5)^2:=by
  rw [horizon,Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ] <;>ring
lemma actual_area(a b L:ℝ)(ha:0<a)(hb:0<b)(hL:0<L):sqrt ((horizon a b L).det)=a^2*b*L^5:=by
  rw [actual_det,Real.sqrt_sq (by positivity)]
/-- Eight-dimensional Einstein area with g_E=e^(−φ/2)g_s, expφ=gs. -/
def density(a b L gs:ℝ):ℝ:=sqrt ((horizon a b L).det)/gs^2
def dualRadius(b ls:ℝ):ℝ:=ls^2/b
def dualCoupling(gs b ls:ℝ):ℝ:=gs*ls/b
theorem actual_Buscher_entropy(a b L gs ls:ℝ)(ha:0<a)(hb:0<b)(hL:0<L)(hg:0<gs)(hs:0<ls):
    density a (dualRadius b ls) L (dualCoupling gs b ls)=density a b L gs:=by
  unfold density
  rw [actual_area _ _ _ ha (by unfold dualRadius;positivity) hL,actual_area _ _ _ ha hb hL]
  unfold dualRadius dualCoupling
  field_simp [hb.ne',hg.ne',hs.ne'] <;>ring
def k(r R ls:ℝ):ℝ:=r*R/ls^2
def b(r R L:ℝ):ℝ:=R*r/L
theorem actual_circle_scales(r R L gs ls:ℝ)(hr:0<r)(hR:0<R)(hL:0<L)(hs:0<ls):
    b r R L/ls=k r R ls*ls/L ∧ dualRadius (b r R L) ls/L=1/k r R ls ∧
    dualCoupling gs (b r R L) ls=gs*(L/ls)/k r R ls:=by
  unfold b k dualRadius dualCoupling
  constructor
  · field_simp [hr.ne',hR.ne',hL.ne',hs.ne'] <;>ring
  constructor <;> field_simp [hr.ne',hR.ne',hL.ne',hs.ne'] <;>ring
/-- λ is Harmark–Obers hep-th/0407094 Eq12.1 convention 2πgsN;
usual D3 flux L⁴=2λℓs⁴, r_h=πL²T, C=2πR. -/
theorem actual_GL_wave_norm(r R L ls lam T:ℝ)(hs:0<ls)
    (flux:L^4=2*lam*ls^4)(thermal:r=Real.pi*L^2*T):
    (k r R ls)^2=lam*(2*Real.pi*R)^2*T^2/2:=by
  unfold k;rw [thermal]
  calc
    _=L^4*(Real.pi^2*T^2*R^2)/ls^4:=by field_simp [hs.ne'] <;>ring
    _=_:=by rw [flux];field_simp [hs.ne'] <;>ring
 
def neutralMass(kc:ℝ):ℝ:=5*Real.pi^3*(kc/(2*Real.pi))^4
def critEpsilon(kc:ℝ):ℝ:=(3/5)*neutralMass kc
theorem actual_GL_neutral_map(kc:ℝ):critEpsilon kc=3*kc^4/(16*Real.pi):=by
  unfold critEpsilon neutralMass
  field_simp [Real.pi_ne_zero] <;>ring
def gdim(lam N V C:ℝ):ℝ:=lam^2*C^3/((2*Real.pi)^3*N^2*V)
def energy(N V C T:ℝ):ℝ:=(3*Real.pi^2/8)*N^2*V*C*T^4
def tHat(lam C T:ℝ):ℝ:=C*T*sqrt (lam/(2*Real.pi))
theorem actual_two_routes(lam N V C T kc:ℝ)(hN:0<N)(hV:0<V)(hl:0<lam)
    (hk:kc^2=lam*C^2*T^2/2):
    gdim lam N V C*energy N V C T=critEpsilon kc ∧ (tHat lam C T)^2=kc^2/Real.pi:=by
  have e:lam*C^2*T^2=2*kc^2:=by linarith
  constructor
  · rw [actual_GL_neutral_map]
    calc
      _=3*(lam*C^2*T^2)^2/(64*Real.pi):=by
        unfold gdim energy
        field_simp [Real.pi_ne_zero,hN.ne',hV.ne'] <;>ring
      _=_:=by rw [e];ring
  · unfold tHat
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity:0≤lam/(2*Real.pi))]
    rw [hk];ring
/- Related conventions in arXiv:hep-th/0510098. -/
theorem actual_critical_energy(lam N V C ep E:ℝ)(hl:0<lam)(hn:0<N)(hv:0<V)(hc:0<C)
    (h:gdim lam N V C*E=ep):
    E=ep*(2*Real.pi)^3*N^2*V/(lam^2*C^3) ∧ ep*(2*Real.pi)^3*N^2*V/(lam*C^3)=lam*E:=by
  have hnz:((2*Real.pi)^3*N^2*V:ℝ)≠0:=by positivity
  have hz:(lam^2*C^3:ℝ)≠0:=by positivity
  unfold gdim at h
  have E0:lam^2*C^3*E=ep*((2*Real.pi)^3*N^2*V):=by
    apply (div_eq_iff hnz).mp
    calc
      _=lam^2*C^3/((2*Real.pi)^3*N^2*V)*E:=by ring
      _=ep:=h
  have E1:E=ep*(2*Real.pi)^3*N^2*V/(lam^2*C^3):=by
    apply (eq_div_iff hz).mpr
    calc
      _=lam^2*C^3*E:=by ring
      _=_:=by rw [E0];ring
  exact ⟨E1,by rw [E1];field_simp [hl.ne',hc.ne'] <;>ring⟩
 
def heatRatio(ep gam:ℝ):ℝ:=1/(1+(6/7)*gam*ep)
theorem actual_heat_ratio_table:heatRatio (71/100) (88/100)=4375/6718 ∧ (177/100:ℝ)/(3*(91/100))=59/91:=by
  norm_num [heatRatio]
theorem actual_rounded_heat(e y:ℝ)(he:705/1000≤e)(he':e≤715/1000)(hy:875/1000≤y)(hy':y≤885/1000):
    (64/100:ℝ)<heatRatio e y ∧ heatRatio e y<66/100:=by
  have ey:0≤e:=by linarith
  have yy:0≤y:=by linarith
  have lo:(875/1000:ℝ)*(705/1000)≤y*e:=mul_le_mul hy he (by norm_num) yy
  have hi:y*e≤(885/1000:ℝ)*(715/1000):=mul_le_mul hy' he' ey (by norm_num)
  have den:0<1+(6/7:ℝ)*(y*e):=by positivity
  unfold heatRatio
  rw [show (6/7:ℝ)*y*e=(6/7)*(y*e) by ring]
  exact ⟨(lt_div_iff₀ den).mpr (by linarith),(div_lt_iff₀ den).mpr (by linarith)⟩
#print axioms actual_det
#print axioms actual_Buscher_entropy
#print axioms actual_two_routes
#print axioms actual_critical_energy
#print axioms actual_rounded_heat
end AdS5CFT4.Moduli.D3SpatialThermalTdualGL
