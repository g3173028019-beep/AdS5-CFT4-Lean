import AdS5CFT4.Moduli.D3Flux
import AdS5CFT4.Moduli.TenS5ScalarMixedConstraint
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos
noncomputable section
namespace AdS5CFT4.Moduli.GlobalFluxEnergy
open Matrix Real MeasureTheory Set AdS5CFT4.Moduli AdS5CFT4.Gauge.KKNonAbelian
open scoped BigOperators
local instance : IsFiniteMeasure sphereMeasure:=inferInstanceAs (IsFiniteMeasure ((volume:Measure D3Transverse).toSphere))
local instance : sphereMeasure.IsOpenPosMeasure:=inferInstanceAs (((volume:Measure D3Transverse).toSphere).IsOpenPosMeasure)
abbrev M:=PMat (Fin 6)
def cart(ω:FiveSphere):Fin 6→ℝ:=fun i=>ω.val i
def D(T:M)(ω:FiveSphere):ℝ:=qWarp T (cart ω)
def R(T:M)(ω:FiveSphere):ℝ:=(T*ᵥcart ω)⬝ᵥ(T*ᵥcart ω)/D T ω
def root4(d:ℝ):ℝ:=sqrt (sqrt d)
def w(d:ℝ):ℝ:=(root4 d)⁻¹^3
lemma root4_pos {d:ℝ}(dp:0<d):0<root4 d:=sqrt_pos.mpr (sqrt_pos.mpr dp)
lemma root4_sq(d:ℝ):root4 d^2=sqrt d:=sq_sqrt (sqrt_nonneg _)
lemma root4_four {d:ℝ}(dp:0<d):root4 d^4=d:=by
 calc _=(root4 d^2)^2:=by ring
      _=d:=by rw [root4_sq,sq_sqrt dp.le]
lemma w_four {d:ℝ}(dp:0<d):w d^4=d⁻¹^3:=by
 calc _=(root4 d^4)⁻¹^3:=by simp only [w,inv_pow,←pow_mul] <;>norm_num
      _=_:=by rw [root4_four dp]
lemma w_pos {d:ℝ}(dp:0<d):0<w d:=pow_pos (inv_pos.mpr (root4_pos dp)) _
/-- Actual h=L²/√Δ tangent metric; original cofactor K.det=Δ is
historically checked for det T=1. -/
theorem actual_proper_density (K:PMat (Fin 5)){d L:ℝ}(dp:0<d)(lp:0<L)(hK:K.det=d):
 sqrt (((L^2/sqrt d)•K).det)=L^5*w d:=by
 rw [Matrix.det_smul,hK,Fintype.card_fin]
 apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg (by positivity) (w_pos dp).le)).mp
 rw [sq_sqrt (by positivity)]
 let p:=root4 d
 have P:0<p:=root4_pos dp
 have h2:p^2=sqrt d:=root4_sq d
 have h4:p^4=d:=root4_four dp
 change (L^2/sqrt d)^5*d=(L^5*p⁻¹^3)^2
 rw [←h2,←h4]
 field_simp [P.ne'] <;>ring
lemma cart_cont(i:Fin 6):Continuous (fun ω:FiveSphere=>cart ω i):=
 (PiLp.continuous_apply 2 (fun _:Fin 6=>ℝ) i).comp continuous_subtypeVal
lemma action_cont(T:M)(i:Fin 6):Continuous (fun ω:FiveSphere=>(T*ᵥcart ω) i):=by
 unfold Matrix.mulVec dotProduct
 exact continuous_finsetSum Finset.univ (fun j _=>continuous_const.mul (cart_cont j))
lemma Dcont(T:M):Continuous (D T):=by
 unfold D qWarp dotProduct
 exact continuous_finsetSum Finset.univ (fun i _=>(cart_cont i).mul (action_cont T i))
lemma Rcont(T:M)(dp:∀ω,0<D T ω):Continuous (R T):=by
 unfold R
 apply Continuous.div _ (Dcont T) (fun ω=>(dp ω).ne')
 unfold dotProduct
 exact continuous_finsetSum Finset.univ (fun i _=>(action_cont T i).mul (action_cont T i))
lemma rootCont(T:M):Continuous (fun ω=>root4 (D T ω)):=continuous_sqrt.comp (continuous_sqrt.comp (Dcont T))
lemma wCont(T:M)(dp:∀ω,0<D T ω):Continuous (fun ω=>w (D T ω)):=
 ((rootCont T).inv₀ (fun ω=>(root4_pos (dp ω)).ne')).pow 3
lemma I{f:FiveSphere→ℝ}(c:Continuous f):Integrable f sphereMeasure:=
 c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
lemma positive_integral{f:FiveSphere→ℝ}(c:Continuous f)(nn:∀ω,0≤f ω)(point:∃ω,0<f ω):
 0<(∫ω,f ω ∂sphereMeasure):=by
 have N:=integral_nonneg (μ:=sphereMeasure) nn
 by_contra! e
 have H: (∫ω,f ω ∂sphereMeasure)=0:=le_antisymm e N
 have A: f=ᵐ[sphereMeasure] 0:=(integral_eq_zero_iff_of_nonneg nn (I c)).mp H
 have E:= (c.ae_eq_iff_eq sphereMeasure continuous_zero).mp A
 obtain ⟨ω,hω⟩:=point
 rw [E] at hω
 exact (lt_irrefl 0) hω
/-- Quantitative measured proper volume deficit from independent
historical determinant-one Gaussian angular fourth norm. -/
theorem measured_deficit(f:FiveSphere→ℝ)(c:Continuous f)(nn:∀ω,0≤f ω)
 (mass:(∫ω,f ω^4 ∂sphereMeasure)=π^3):
 (3/4)*(∫ω,(f ω-1)^2 ∂sphereMeasure)≤π^3-(∫ω,f ω ∂sphereMeasure):=by
 have cL:Continuous (fun ω=>3*(f ω-1)^2):=by fun_prop
 have cR:Continuous (fun ω=>f ω^4-4*f ω+3):=by fun_prop
 have H:=integral_mono (I cL) (I cR) (fun ω=>show 3*(f ω-1)^2≤f ω^4-4*f ω+3 from by
   have P:0≤(f ω-1)^2*((f ω)^2+2*f ω):=mul_nonneg (sq_nonneg _) (by positivity [nn ω])
   nlinarith [P])
 have e1:(∫ω,3*(f ω-1)^2 ∂sphereMeasure)=3*(∫ω,(f ω-1)^2 ∂sphereMeasure):=by rw [integral_const_mul]
 have e2:(∫ω,f ω^4-4*f ω ∂sphereMeasure)=(∫ω,f ω^4 ∂sphereMeasure)-(∫ω,4*f ω ∂sphereMeasure):=
   integral_sub (I (c.pow 4)) (I (continuous_const.mul c))
 have e3:(∫ω,f ω^4-4*f ω+3 ∂sphereMeasure)=(∫ω,f ω^4-4*f ω ∂sphereMeasure)+(∫ω,(3:ℝ) ∂sphereMeasure):=
   integral_add (I ((c.pow 4).sub (continuous_const.mul c))) (integrable_const 3)
 rw [e1,e3,e2,integral_const_mul,integral_const,smul_eq_mul,fiveSphere_area,mass] at H
 linarith
lemma measured_deficit_strict(f:FiveSphere→ℝ)(c:Continuous f)(nn:∀ω,0≤f ω)
 (mass:(∫ω,f ω^4 ∂sphereMeasure)=π^3)(neq:∃ω,f ω≠1):
 (∫ω,f ω ∂sphereMeasure)<π^3:=by
 have A:=measured_deficit f c nn mass
 have B:0<(∫ω,(f ω-1)^2 ∂sphereMeasure):=by
   apply positive_integral (by fun_prop) (fun ω=>sq_nonneg _)
   obtain ⟨ω,h⟩:=neq
   exact ⟨ω,sq_pos_of_ne_zero (sub_ne_zero.mpr h)⟩
 linarith
def volD(L:ℝ)(T:M)(ω:FiveSphere):ℝ:=L^5*w (D T ω)
def amp(L:ℝ)(T:M)(ω:FiveSphere):ℝ:=(T.trace-2*R T ω)/(L*root4 (D T ω))
def vol(L:ℝ)(T:M):ℝ:=∫ω,volD L T ω ∂sphereMeasure
def flux(L:ℝ)(T:M):ℝ:=∫ω,amp L T ω*volD L T ω ∂sphereMeasure
def energy(L:ℝ)(T:M):ℝ:=∫ω,(amp L T ω)^2*volD L T ω ∂sphereMeasure
lemma volCont(L:ℝ)(T:M)(dp:∀ω,0<D T ω):Continuous (volD L T):=continuous_const.mul (wCont T dp)
lemma ampCont {L:ℝ}(lp:0<L)(T:M)(dp:∀ω,0<D T ω):Continuous (amp L T):=
 (continuous_const.sub (continuous_const.mul (Rcont T dp))).div (continuous_const.mul (rootCont T)) (fun ω=>mul_ne_zero lp.ne' (root4_pos (dp ω)).ne')
/-- True original physical background F5 frame coefficient times proper
volume element gives original magnetic density. -/
lemma actual_flux_density {L:ℝ}(lp:0<L)(T:M)(dp:∀ω,0<D T ω)(ω:FiveSphere):
 amp L T ω*volD L T ω=L^4*(T.trace-2*R T ω)/D T ω:=by
 unfold amp volD w
 let p:=root4 (D T ω)
 have h4:p^4=D T ω:=root4_four (dp ω)
 have P:0<p:=root4_pos (dp ω)
 change (T.trace-2*R T ω)/(L*p)*(L^5*p⁻¹^3)=_
 rw [←h4]
 field_simp [lp.ne',P.ne'] <;>ring
lemma actual_volume_deficit {L:ℝ}(lp:0<L)(T:M)(dp:∀ω,0<D T ω)
 (mass:(∫ω,(D T ω)⁻¹^3 ∂sphereMeasure)=π^3):
 (3/4)*L^5*(∫ω,(w (D T ω)-1)^2 ∂sphereMeasure)≤π^3*L^5-vol L T:=by
 have mass':(∫ω,w (D T ω)^4 ∂sphereMeasure)=π^3:=by simp_rw [w_four (dp _)];exact mass
 have H:=measured_deficit _ (wCont T dp) (fun ω=>(w_pos (dp ω)).le) mass'
 unfold vol volD;rw [integral_const_mul]
 exact (by nlinarith [mul_le_mul_of_nonneg_right H (by positivity:0≤L^5)])
lemma actual_volume_strict {L:ℝ}(lp:0<L)(T:M)(dp:∀ω,0<D T ω)
 (mass:(∫ω,(D T ω)⁻¹^3 ∂sphereMeasure)=π^3)(neq:∃ω,w (D T ω)≠1):vol L T<π^3*L^5:=by
 have mass':(∫ω,w (D T ω)^4 ∂sphereMeasure)=π^3:=by simp_rw [w_four (dp _)];exact mass
 have H:=measured_deficit_strict _ (wCont T dp) (fun ω=>(w_pos (dp ω)).le) mass' neq
 unfold vol volD;rw [integral_const_mul]
 calc _<L^5*π^3:=mul_lt_mul_of_pos_left H (by positivity)
      _=_:=by ring
lemma fixed_weight_bound(f p:FiveSphere→ℝ)(cf:Continuous f)(cp:Continuous p)(pn:∀ω,0≤p ω)(vp:0<(∫ω,p ω ∂sphereMeasure)):
 (∫ω,f ω*p ω ∂sphereMeasure)^2≤(∫ω,p ω ∂sphereMeasure)*(∫ω,f ω^2*p ω ∂sphereMeasure):=by
 let V:=∫ω,p ω ∂sphereMeasure
 let Q:=∫ω,f ω*p ω ∂sphereMeasure
 let E:=∫ω,f ω^2*p ω ∂sphereMeasure
 have H:0≤(∫ω,(V*f ω-Q)^2*p ω ∂sphereMeasure):=integral_nonneg (fun ω=>mul_nonneg (sq_nonneg _) (pn ω))
 have C:(fun ω=>(V*f ω-Q)^2*p ω)=(fun ω=>V^2*(f ω^2*p ω)-2*V*Q*(f ω*p ω)+Q^2*p ω):=by funext ω;ring
 rw [C,integral_add (I (by fun_prop)) (I (by fun_prop)),integral_sub (I (by fun_prop)) (I (by fun_prop)),integral_const_mul,integral_const_mul,integral_const_mul] at H
 change 0≤V^2*E-(2*V*Q)*Q+Q^2*V at H
 change Q^2≤V*E
 by_contra! bad
 have N:V*(V*E-Q^2)<0:=mul_neg_of_pos_of_neg vp (by linarith)
 nlinarith
/-- Actual fixed RR flux proper-volume stress square bound. Historical
independent physical Gaussian mass and F5 Stokes flux equations input;
not complete gravitational energy or dynamical stability. -/
theorem actual_fixed_flux_energy {L:ℝ}(lp:0<L)(T:M)(dp:∀ω,0<D T ω)
 (mass:(∫ω,(D T ω)⁻¹^3 ∂sphereMeasure)=π^3)
 (mag:(∫ω,(T.trace-2*R T ω)/D T ω ∂sphereMeasure)=4*π^3):
 16*π^3*L^3≤energy L T:=by
 have P:∀ω,0<volD L T ω:=fun ω=>mul_pos (by positivity) (w_pos (dp ω))
 let ω0:FiveSphere:=⟨EuclideanSpace.single (0:Fin 6) (1:ℝ),by rw [Metric.mem_sphere,dist_zero_right];simp⟩
 have Vp:0<vol L T:=positive_integral (volCont L T dp) (fun ω=>(P ω).le) ⟨ω0,P ω0⟩
 have Vb:=actual_volume_deficit lp T dp mass
 have N:0≤(∫ω,(w (D T ω)-1)^2 ∂sphereMeasure):=integral_nonneg (fun _=>sq_nonneg _)
 have Vle:vol L T≤π^3*L^5:=by nlinarith [mul_nonneg (by positivity:0≤(3/4:ℝ)*L^5) N]
 have Q:flux L T=4*π^3*L^4:=by
   unfold flux;simp_rw [actual_flux_density lp T dp, mul_div_assoc];rw [integral_const_mul,mag];ring
 have C:=fixed_weight_bound (amp L T) (volD L T) (ampCont lp T dp) (volCont L T dp) (fun ω=>(P ω).le) Vp
 change (flux L T)^2≤vol L T*energy L T at C
 rw [Q] at C
 calc _=(4*π^3*L^4)^2/(π^3*L^5):=by field_simp [lp.ne',pi_ne_zero] <;>ring
      _≤(4*π^3*L^4)^2/vol L T:=div_le_div_of_nonneg_left (sq_nonneg _) Vp Vle
      _≤energy L T:=(div_le_iff₀ Vp).2 (by simpa only [mul_comm,mul_left_comm,mul_assoc] using C)
#print axioms actual_proper_density
#print axioms measured_deficit
#print axioms measured_deficit_strict
#print axioms actual_volume_deficit
#print axioms actual_volume_strict
#print axioms fixed_weight_bound
#print axioms actual_fixed_flux_energy
end AdS5CFT4.Moduli.GlobalFluxEnergy
