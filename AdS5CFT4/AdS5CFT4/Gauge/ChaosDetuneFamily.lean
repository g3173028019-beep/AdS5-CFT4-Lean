import AdS5CFT4.Gauge.ChaosDetuneUVJet
import AdS5CFT4.Gauge.ChaosEulerFamily
/-! # Holomorphic horizon, source and vev trajectories at the pole-skipping point
The entire physical intervals 1/2≤u≤1 and 0≤u≤1/2 overlap at u=1/2.
No local Frobenius series is silently extended across the bulk. Parameter
space is resolved by e=3(w/q)²−2, r=(1+iw)/e, including the exceptional
divisor e=0 on which the horizon boundary condition depends on r. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Detune.Code
open Real Complex Set Filter Rad Euler
open Rad.R (Safe)
open AdS5CFT4.Gauge.BulkSound (S xM)
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open AdS5CFT4.Gauge.VectorShear (zero)
open scoped ContDiff Topology
def uvRad:AdS5CFT4.Gauge.BulkSound.S:=(1/2:ℂ)•xM
def hrRad:AdS5CFT4.Gauge.BulkSound.S:=1-uvRad
def ur (x:Seg):ℝ:=(x:ℝ)/2
def hr (x:Seg):ℝ:=1-ur x
theorem uv_val (x:Seg):uvRad x=(ur x:ℂ):=by change (1/2:ℂ)*(x:ℝ)=_;unfold ur;push_cast;ring
theorem hr_val (x:Seg):hrRad x=(hr x:ℂ):=by change 1-uvRad x=_;rw [uv_val];unfold hr;push_cast;ring
theorem hr_bounds (x:Seg):1/2≤hr x ∧ hr x≤1:=by unfold hr ur;constructor <;>linarith [x.property.1,x.property.2]
theorem uv_bounds (x:Seg):0≤ur x ∧ ur x≤1/2:=by unfold ur;constructor <;>linarith [x.property.1,x.property.2]
def logKernel:AdS5CFT4.Gauge.BulkSound.S:=⟨fun x=>((ur x*Real.log (ur x):ℝ):ℂ),Complex.continuous_ofReal.comp (Real.continuous_mul_log.comp (continuous_subtypeVal.div_const 2))⟩
def HL (p:Param) (f:R):AdS5CFT4.Gauge.BulkSound.S:=(-1/2:ℂ)•R.lift hrRad p (R.dd 1 f)
def HG (p:Param):Euler.Data:=⟨lam p.1 p.2,1,HL p hor.aa,HL p hor.ab,HL p hor.ba,HL p hor.bb,0,0,0⟩
def UL (p:Param) (f:R):AdS5CFT4.Gauge.BulkSound.S:=R.lift uvRad p f
def rawF (p:Param) (A L:R):AdS5CFT4.Gauge.BulkSound.S:=UL p A+logKernel*UL p L
def Fz (p:Param):AdS5CFT4.Gauge.BulkSound.S:=rawF p fZ fZL
def Fy (p:Param):AdS5CFT4.Gauge.BulkSound.S:=rawF p fY fYL
def mix (p:Param):AdS5CFT4.Gauge.BulkSound.S:=Fy p-((1/2:ℂ)•UL p b0)*uvRad*Fz p
def UG (p:Param) (src vev:ℂ):Euler.Data:=
  ⟨0,(2*vev-src*mix p zero)/(p.1-1)^2,(1/2:ℂ)•UL p uv.aa,(1/2:ℂ)•UL p uv.ab,
   (1/2:ℂ)•UL p uv.ba,(1/2:ℂ)•UL p uv.bb,(src/2)•Fz p,0,src•mix p⟩
theorem HOK (p:Param) (P:Divs p):Euler.OK HG p:=by
  have T:=hor_safe p 1 P (by norm_num) one_ne_zero
  have O (x:Seg):Safe p (hrRad x) hor.aa ∧ Safe p (hrRad x) hor.ab ∧ Safe p (hrRad x) hor.ba ∧ Safe p (hrRad x) hor.bb:=by
    rw [hr_val];have n:(hr x:ℂ)≠0:=ofReal_ne_zero.mpr (by linarith [(hr_bounds x).1])
    exact hor_safe p _ P (by exact_mod_cast (show 1+hr x≠0 by linarith [(hr_bounds x).1])) n
  have hL {f:R} (H:∀x:Seg,Safe p (hrRad x) f) (K:Safe p 1 f):ContDiffAt ℂ ω (fun z=>HL z f) p:=
    (R.holo _ _ _ (fun x=>R.dd_safe f p _ _ (H x) K)).const_smul _
  refine ⟨by unfold HG lam;fun_prop,contDiffAt_const,hL (fun x=>(O x).1) T.1,hL (fun x=>(O x).2.1) T.2.1,
    hL (fun x=>(O x).2.2.1) T.2.2.1,hL (fun x=>(O x).2.2.2) T.2.2.2,contDiffAt_const,contDiffAt_const,contDiffAt_const⟩
attribute [local irreducible] UL Fz Fy mix
set_option maxHeartbeats 400000 in
theorem UOK (p:Param) (P:Divs p) (ne:p.1≠1) (src vev:ℂ):Euler.OK (fun z=>UG z src vev) p:=by
  have std (x:Seg):Standard p (uvRad x):=⟨P.1,by rw [uv_val];exact_mod_cast (show 1+ur x≠0 by linarith [(uv_bounds x).1])⟩
  have hf (x:Seg):1-uvRad x*uvRad x≠0:=by rw [uv_val];exact_mod_cast (show 1-ur x*ur x≠0 by nlinarith [(uv_bounds x).1,(uv_bounds x).2, mul_pos (show 0<1-ur x by linarith [(uv_bounds x).2]) (show 0<1+ur x by linarith [(uv_bounds x).1])])
  have O (x:Seg):=uv_safe p (uvRad x) (std x) (hf x)
  have J (x:Seg):=forcing_safe p (uvRad x) (std x) (hf x)
  have B0:=((uv_base_safe p 0 ⟨P.1,by norm_num⟩ (by norm_num)).2.1)
  have hL {f:R} (H:∀x:Seg,R.Safe p (uvRad x) f):ContDiffAt ℂ ω (fun z=>UL z f) p:=by unfold UL;exact R.holo _ _ _ H
  have ha:=hL (fun x=>(O x).1);have hb:=hL (fun x=>(O x).2.1);have hc:=hL (fun x=>(O x).2.2.1);have hd:=hL (fun x=>(O x).2.2.2)
  have f1:=hL (fun x=>(J x).1);have f2:=hL (fun x=>(J x).2.1);have f3:=hL (fun x=>(J x).2.2.1);have f4:=hL (fun x=>(J x).2.2.2)
  have bb:ContDiffAt ℂ ω (fun z=>UL z b0) p:=hL (fun x=>(R.atU_safe ..).2 B0)
  have F:ContDiffAt ℂ ω Fz p:=by unfold Fz rawF;exact f3.add (contDiffAt_const.mul f4)
  have Y:ContDiffAt ℂ ω Fy p:=by unfold Fy rawF;exact f1.add (contDiffAt_const.mul f2)
  have M:ContDiffAt ℂ ω mix p:=by unfold mix;exact Y.sub (((bb.const_smul _).mul contDiffAt_const).mul F)
  let Eval : AdS5CFT4.Gauge.BulkSound.S →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ (zero:Seg)
  have H:ContDiffAt ℂ ω (fun z=>mix z zero) p:=by
    change ContDiffAt ℂ ω (fun z=>Eval (mix z)) p
    exact Eval.contDiff.contDiffAt.comp p M
  have init:ContDiffAt ℂ ω (fun z:Param=>(2*vev-src*mix z zero)/(z.1-1)^2) p:=
    (contDiffAt_const.sub (contDiffAt_const.mul H)).div ((contDiffAt_fst.sub contDiffAt_const).pow 2) (pow_ne_zero _ (sub_ne_zero.mpr ne))
  unfold Euler.OK UG
  exact ⟨contDiffAt_const,init,ha.const_smul _,hb.const_smul _,hc.const_smul _,hd.const_smul _,F.const_smul _,contDiffAt_const,M.const_smul _⟩
theorem horizon_germ (r:ℂ):∃σ:ℝ,ContDiffAt ℂ ω (fun z:Param=>Euler.sol 0 σ (HG z)) (0,r) ∧
    ∀ᶠ z in 𝓝 (0,r),Euler.Law 0 (HG z) (Euler.sol 0 σ (HG z)):=by
  apply family;exact HOK _ (by norm_num [Divs]);norm_num [HG,lam]
theorem boundary_germ (r src vev:ℂ):∃σ:ℝ,ContDiffAt ℂ ω (fun z:Param=>Euler.sol 1 σ (UG z src vev)) (0,r) ∧
    ∀ᶠ z in 𝓝 (0,r),Euler.Law 1 (UG z src vev) (Euler.sol 1 σ (UG z src vev)):=by
  apply family;exact UOK _ (by norm_num [Divs]) (by norm_num) src vev;norm_num [UG]
#print axioms horizon_germ
#print axioms boundary_germ
end AdS5CFT4.Gauge.Chaos.Detune.Code
