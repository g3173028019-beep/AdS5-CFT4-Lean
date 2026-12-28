import AdS5CFT4.Gauge.ChaosDetuneAlgebra
import AdS5CFT4.Gauge.ChaosDetuneFamily
/-! # Physical boundary data of the two half-interval shooting constructions
The horizon normalization is H(1)=1, Z(1)=r²/2. At the other end source
and subtracted response are independently specified, not equated to a
cutoff value. The matching uses the actual Y,Z system at u=1/2. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Detune.Code
open Real Complex Set Filter Rad Euler
open AdS5CFT4.Gauge.BulkSound (S xM extn ext_cont ext_val)
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open AdS5CFT4.Gauge.VectorShear (zero)
open scoped ContDiff Topology
def hstate (p:Param) (V:X) (x:Seg):ℂ × ℂ:=(hY p (V.1 x) (V.2 x),hZ p (V.1 x) (V.2 x))
def ustate (p:Param) (src:ℂ) (V:X) (x:Seg):ℂ × ℂ:=
  (UY p src (ur x) (Real.log (ur x)) (V.1 x) (V.2 x),UZ p src (ur x) (Real.log (ur x)) (V.1 x))
def mid:Seg:=⟨1,by norm_num,by norm_num⟩
theorem h_init (p:Param) (P:‖lam p.1 p.2‖<1) {v:Euler.X} (L:Euler.Law 0 (HG p) v):
    hstate p v zero=(1,mixK p):=by
  obtain ⟨Y,Z⟩:=Euler.tip L
  change v.1 zero=1 at Y
  change ((0:ℂ)+1-lam p.1 p.2)*v.2 zero=0 at Z
  have n:1-lam p.1 p.2≠0:=sub_ne_zero.mpr (by intro e;rw [←e,norm_one] at P;exact lt_irrefl _ P)
  simp only [zero_add] at Z
  rw [hstate,Y,(mul_eq_zero.mp Z).resolve_left n];simp [hY,hZ]
theorem u_init {p:Param} (ne:p.1≠1) (src vev:ℂ) {v:X} (L:Law 1 (UG p src vev) v):
    v.2 zero+R.eval p 0 uvB*v.1 zero/2=vev:=by
  obtain ⟨P,Q⟩:=Euler.tip L
  change v.1 zero=(2*vev-src*mix p zero)/(p.1-1)^2 at P
  change ((1:ℂ)+1-0)*v.2 zero=src*mix p zero at Q
  have b: R.eval p 0 uvB=(p.1-1)^2:=by simpa only [b0,R.atU_val] using (logarithm_from_matrix p).2
  rw [b,P];field_simp [sub_ne_zero.mpr ne];linear_combination Q
theorem u_source (p:Param) (src:ℂ) (v:X): (ustate p src v zero).1=src:=by simp [ustate,UY,PY,py,ur,zero]
def regularized (p:Param) (V:Euler.X) (x:Seg):=V.2 x+(R.eval p 0 uvB)*V.1 x/2
theorem subtracted_limit {p:Param} (ne:p.1≠1) (src vev:ℂ) {v:X} (L:Law 1 (UG p src vev) v):
    Tendsto (fun t:ℝ=>extn v.2 (2*t)+R.eval p 0 uvB*extn v.1 (2*t)/2) (𝓝[>] 0) (𝓝 vev):=by
  have c:Continuous (fun t:ℝ=>extn v.2 (2*t)+R.eval p 0 uvB*extn v.1 (2*t)/2):=by have X:=ext_cont v.1;have Y:=ext_cont v.2;fun_prop
  have T:=c.continuousAt (x:=0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have k (X:AdS5CFT4.Gauge.BulkSound.S):extn X 0=X zero:=ext_val X zero
  simpa only [mul_zero,k,u_init ne src vev L] using T
def det (a b:ℂ × ℂ):=a.1*b.2-a.2*b.1
def horizon (s:ℝ) (p:Param):=hstate p (Euler.sol 0 s (HG p)) mid
def boundary (s:ℝ) (src vev:ℂ) (p:Param):=ustate p src (Euler.sol 1 s (UG p src vev)) mid
def Evans (hs us:ℝ) (src vev:ℂ) (p:Param):=det (horizon hs p) (boundary us src vev p)
theorem analytic_horizon {p:Param} {s:ℝ} (P:Divs p) (Y:ContDiffAt ℂ ω (fun z=>Euler.sol 0 s (HG z)) p):
    ContDiffAt ℂ ω (horizon s) p:=by
  have E0:= (ContinuousMap.evalCLM ℂ mid).contDiff.contDiffAt.comp p (contDiffAt_fst.comp p Y)
  have E1:= (ContinuousMap.evalCLM ℂ mid).contDiff.contDiffAt.comp p (contDiffAt_snd.comp p Y)
  have v:ContDiffAt ℂ ω mixV p:=by
    unfold mixV lam
    exact (contDiffAt_fst.pow 2).div (contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_fst.mul contDiffAt_snd))) (mul_ne_zero (by norm_num) P.2)
  have k:ContDiffAt ℂ ω mixK p:=by unfold mixK;exact contDiffAt_snd.pow 2 |>.div_const 2
  have h:ContDiffAt ℂ ω (fun z=>hY z ((Euler.sol 0 s (HG z)).1 mid) ((Euler.sol 0 s (HG z)).2 mid)) p:=by
    unfold hY;exact E0.add (v.mul E1)
  unfold horizon hstate hZ
  exact h.prodMk ((k.mul h).add E1)
set_option maxHeartbeats 450000 in
theorem analytic_U (p:Param) (P:Divs p) (src vev:ℂ) (s:ℝ) (Y:ContDiffAt ℂ ω (fun z=>Euler.sol 1 s (UG z src vev)) p):
    ContDiffAt ℂ ω (boundary s src vev) p:=by
  have E0:= (ContinuousMap.evalCLM ℂ mid).contDiff.contDiffAt.comp p (contDiffAt_fst.comp p Y)
  have E1:= (ContinuousMap.evalCLM ℂ mid).contDiff.contDiffAt.comp p (contDiffAt_snd.comp p Y)
  have hL {f:R} (H:R.Safe p 0 f):ContDiffAt ℂ ω (fun z=>R.eval z 0 f) p:=by
    induction f with
    | k|u=>exact contDiffAt_const
    | e=>exact contDiffAt_fst
    | r=>exact contDiffAt_snd
    | plus a b A B=>exact (A H.1).add (B H.2)
    | neg a A=>exact (A H).neg
    | times a b A B=>exact (A H.1).mul (B H.2)
    | iv a A=>exact (A H.1).inv H.2
  obtain ⟨A,B,C,D⟩:=uv_base_safe p 0 ⟨P.1,by norm_num⟩ (by norm_num)
  have L:R.Safe p 0 logY:=by simp [logY,b0,uvC0,R.atU_safe,half,R.Safe,B,C]
  have Z:R.Safe p 0 logZ:=by simp [logZ,uvD0,uvC0,R.atU_safe,D,C]
  have A1:=hL A;have B1:=hL B;have C1:=hL C;have L1:=hL L;have Z1:=hL Z
  have PYH:ContDiffAt ℂ ω (fun z=>PY z (ur mid) (Real.log (ur mid))) p:=by
    unfold PY py
    exact (contDiffAt_const.add (A1.mul contDiffAt_const)).add ((L1.mul contDiffAt_const).mul contDiffAt_const)
  have PZH:ContDiffAt ℂ ω (fun z=>PZ z (ur mid) (Real.log (ur mid))) p:=by
    unfold PZ pz
    exact ((C1.mul contDiffAt_const).mul contDiffAt_const).add ((Z1.mul contDiffAt_const).mul contDiffAt_const)
  unfold boundary ustate UY UZ
  exact ((contDiffAt_const.mul PYH).add (contDiffAt_const.mul (E1.add ((B1.mul E0).div_const 2)))).prodMk
    ((contDiffAt_const.mul PZH).add (contDiffAt_const.mul E0))
#print axioms u_init
end AdS5CFT4.Gauge.Chaos.Detune.Code
