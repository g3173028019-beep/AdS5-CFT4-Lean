import AdS5CFT4.Gauge.GPPZVectorLongitudinal
/-! Genuine lowest longitudinal anomaly-multiplet mode at q=8/L².
Unlike transverse TT graviphoton, this involves the radial component
and the longitudinal charge constraint. Actual compactified master
equation (137) of hep-th/0009156v3 is derived from original Proca
coefficients; C=v gives a bounded IR and source-free UV mode. -/
noncomputable section
namespace AdS5CFT4.Gauge.GPPZVector
open Real Filter Set AdS5CFT4.Moduli.RGWall.GPPZ
open scoped Topology

def Cprofile(L:ℝ)(C:ℝ→ℝ)(u:ℝ):ℝ:=C (gap L u)
def Cflux(L:ℝ)(C1:ℝ→ℝ)(u:ℝ):ℝ:=L/2*gap L u*(1-gap L u)*C1 (gap L u)

theorem actual_Cflux {L u:ℝ}(lp:0<L)(up:0<u){C C1:ℝ→ℝ}
    (h:HasDerivAt C (C1 (gap L u)) (gap L u)):
    deriv (Cprofile L C) u/Bmass L u=Cflux L C1 u:=by
  have D:deriv (Cprofile L C) u=C1 (gap L u)*(2*Z L u^2/L):=(h.comp u (gap_jet L u)).deriv
  rw [D,(actual_mass_weights lp up).2]
  unfold Cflux
  have E:1-gap L u=Z L u^2:=by unfold gap;ring
  rw [E]
  field_simp [lp.ne',(gap_pos lp up).ne'] <;>ring

theorem actual_compact_master {L u:ℝ}(lp:0<L)(up:0<u)(ω:ℝ){C C1:ℝ→ℝ}{C2:ℝ}
    (h1:HasDerivAt C1 C2 (gap L u)):
    longitudinalMaster L u ω (Cprofile L C u) (deriv (Cflux L C1) u)=
      Z L u^2*(gap L u*(1-gap L u)*C2+(1-2*gap L u)*C1 (gap L u)+
       (ω^2*L^2/4-1/gap L u)*C (gap L u)):=by
  have h:=((((gap_jet L u).mul ((gap_jet L u).const_sub 1)).mul (h1.comp u (gap_jet L u))).const_mul (L/2))
  have E:deriv (Cflux L C1) u=(L/2)*((2*Z L u^2/L*(1-gap L u)+gap L u*(-(2*Z L u^2/L)))*C1 (gap L u)+
    gap L u*(1-gap L u)*(C2*(2*Z L u^2/L))) :=by
    convert h.deriv using 1
    · congr 1;funext x;unfold Cflux;simp only [Pi.mul_apply,Function.comp_apply];ring
    · simp only [Pi.mul_apply,Function.comp_apply] <;>ring
  rw [longitudinalMaster,E,(actual_mass_weights lp up).1,(Tensor.exp_warp lp up).1]
  unfold Cprofile
  field_simp [lp.ne',(z_pos L u).ne',(gap_pos lp up).ne'] <;>ring

def lowω(L:ℝ):ℝ:=sqrt 8/L
def lowC(L u:ℝ):ℝ:=gap L u
def lowb(L u:ℝ):ℝ:=L/(2*lowω L)*gap L u*Z L u^2
def lowc(L u:ℝ):ℝ:=L^2/4*gap L u*Z L u^2

theorem low_omega {L:ℝ}(lp:0<L):0<lowω L ∧ lowω L^2=8/L^2:=by
  unfold lowω
  refine ⟨by positivity,?_⟩
  rw [div_pow,Real.sq_sqrt (by norm_num:0≤(8:ℝ))]

theorem low_master {L u:ℝ}(lp:0<L)(up:0<u):
    longitudinalMaster L u (lowω L) (lowC L u) (deriv (Cflux L (fun _=>1)) u)=0:=by
  change longitudinalMaster L u (lowω L) (Cprofile L (fun v=>v) u) _=0
  rw [actual_compact_master lp up (lowω L) (hasDerivAt_const _ (1:ℝ)),(low_omega lp).2]
  field_simp [lp.ne',(gap_pos lp up).ne'] <;>ring

theorem actual_low_reconstruction {L u:ℝ}(lp:0<L)(up:0<u):
    Cmass L u*lowc L u=lowC L u ∧
    conservedRow L u (lowω L) (lowb L u) (deriv (lowC L) u)=0 ∧
    radialRow L u (lowω L) (deriv (lowb L) u) (lowc L u)=0:=by
  have w:lowω L≠0:=(low_omega lp).1.ne'
  have c: Cmass L u*lowc L u=lowC L u:=by
    rw [(actual_mass_weights lp up).1];unfold lowc lowC
    field_simp [lp.ne',(z_pos L u).ne'] <;>ring
  have bEq:(lowb L)=(fun u=>Cflux L (fun _=>1) u/lowω L):=by
    funext x;unfold lowb Cflux
    have E:1-gap L x=Z L x^2:=by unfold gap;ring
    rw [E];ring
  have Cn: Cmass L u≠0:=by rw [(actual_mass_weights lp up).1];exact div_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero _ lp.ne') (pow_ne_zero _ (z_pos L u).ne'))
  have cc:lowc L u=lowC L u/Cmass L u:=by field_simp [Cn];linear_combination c
  have hb:HasDerivAt (Cflux L (fun _=>1))
      ((L/2)*(2*Z L u^2/L*(1-gap L u)-gap L u*(2*Z L u^2/L))) u:=by
    convert (((gap_jet L u).mul ((gap_jet L u).const_sub 1)).const_mul (L/2)) using 1
    · funext x;unfold Cflux;simp only [Pi.mul_apply,mul_one];ring
    · ring
  refine ⟨c,?_,?_⟩
  · rw [conservedRow,show deriv (lowC L) u=2*Z L u^2/L from (gap_jet L u).deriv,(actual_mass_weights lp up).2]
    unfold lowb
    field_simp [w,lp.ne',(gap_pos lp up).ne'] <;>ring
  · rw [bEq,(hb.div_const _).deriv,cc,←hb.deriv]
    exact (actual_master_reconstruction lp up w).mpr (low_master lp up)

#print axioms actual_compact_master
#print axioms actual_low_reconstruction
end AdS5CFT4.Gauge.GPPZVector
