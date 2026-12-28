import AdS5CFT4.Perturbative.S4MirrorDynReadout
/-! The measured dynamical residue at each true shifted root.
The quotient P(v)/(v-u) is an explicit cubic on the root constraint.
It tends to P'(u), so multiplying the original rational transfer by
(q-p) yields the claimed residue on the actual punctured neighborhood.
Both the upper plus family and (via reflection) the upper minus family
are retained; Q=1 real apparent poles remain canceled as before. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Filter
open scoped Topology ComplexConjugate
set_option backward.isDefEq.respectTransparency false
def Pdiff(u v:ℂ):ℂ:=(35/12)*(v^3+u*v^2+u^2*v+u^3)-(65/24)*(v+u)
theorem Pdiff_self(u:ℂ):Pdiff u u=Pprime u:=by unfold Pdiff Pprime;ring
theorem P_difference(u v:ℂ)(U:P u=0):P v=(v-u)*Pdiff u v:=by unfold P Pdiff at *;linear_combination U
def plusRegDen(Q u z:ℂ):ℂ:=
  D Q z^4*P ((z-I*(Q-1))/2)*P ((z+I*(Q-1))/2)*
    P ((z+I*(Q+1))/2)*Pdiff u ((z-I*(Q+1))/2)
def plusRegular(Q u z:ℂ):ℂ:=32*Q^2*numFactor Q z^2/plusRegDen Q u z
theorem plusRegDen_at(Q u:ℂ):
    plusRegDen Q u (polePlus Q u)=dynDRoot Q u^4*P (u+I)*P (u+I*Q)*P (u+I*(Q+1))*Pprime u:=by
  unfold plusRegDen dynDRoot
  rw [show (polePlus Q u-I*(Q-1))/2=u+I by unfold polePlus;ring,
    show (polePlus Q u+I*(Q-1))/2=u+I*Q by unfold polePlus;ring,
    show (polePlus Q u+I*(Q+1))/2=u+I*(Q+1) by unfold polePlus;ring,
    show (polePlus Q u-I*(Q+1))/2=u by unfold polePlus;ring,Pdiff_self]
theorem plusReg_at(Q u:ℂ):plusRegular Q u (polePlus Q u)=plusRes Q u:=by
  unfold plusRegular plusRes dynCRoot
  rw [plusRegDen_at]
theorem original_den_factor(Q u z:ℂ)(U:P u=0):
    D Q z^4*R Q z=(z-polePlus Q u)/2*plusRegDen Q u z:=by
  unfold R
  rw [P_difference u ((z-I*(Q+1))/2) U]
  unfold plusRegDen polePlus
  ring
theorem plusRegDen_cont (Q u:ℂ):Continuous (plusRegDen Q u):=by
  have P0:Continuous P:=by unfold P;fun_prop
  have D0:Continuous (D Q):=by unfold D;fun_prop
  have C0:Continuous (Pdiff u):=by unfold Pdiff;fun_prop
  have A:Continuous (fun z:ℂ=>(z-I*(Q-1))/2):=(continuous_id.sub continuous_const).div_const _
  have B:Continuous (fun z:ℂ=>(z+I*(Q-1))/2):=(continuous_id.add continuous_const).div_const _
  have C:Continuous (fun z:ℂ=>(z+I*(Q+1))/2):=(continuous_id.add continuous_const).div_const _
  have E:Continuous (fun z:ℂ=>(z-I*(Q+1))/2):=(continuous_id.sub continuous_const).div_const _
  exact ((((D0.pow 4).mul (P0.comp A)).mul (P0.comp B)).mul (P0.comp C)).mul (C0.comp E)

private theorem numFactor_continuous(Q:ℂ):Continuous (numFactor Q):=by
  have D0:Continuous (D Q):=continuous_pow 2 |>.add continuous_const
  have A0:Continuous (A Q):=by
    unfold A
    exact (continuous_const.sub (continuous_const.mul (continuous_pow 2))).div_const _
  unfold numFactor
  exact (A0.mul D0).sub continuous_const

private theorem continuous_ratio_at (f g:ℂ→ℂ)(p:ℂ)
    (F:Continuous f)(G:Continuous g)(N:g p≠0):ContinuousAt (fun z=>f z/g z) p:=
  F.continuousAt.div G.continuousAt N

theorem actual_plus_residue(q:ℝ)(N:q≠0)(M:q≠ -1)(i:Fin 4):
    Tendsto (fun z:ℂ=>(z-polePlus q (root4 i))*rationalKernel q z)
      (𝓝[≠] (polePlus q (root4 i))) (𝓝 (plusRes q (root4 i))):=by
  let u:=root4 i
  have U:P u=0:=physical_roots i
  obtain ⟨Dne,B,C,E⟩:=root_factor_nonzero q N M i
  have F:=root_derivative_ne i
  have K:plusRegDen q u (polePlus q u)≠0:=by
    rw [plusRegDen_at]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 Dne) B) C) E) F
  have T:Continuous (plusRegDen q u):=plusRegDen_cont q u
  have C:Continuous (fun z:ℂ=>32*(q:ℂ)^2*numFactor q z^2):=
    continuous_const.mul ((numFactor_continuous q).pow 2)
  have W:ContinuousAt (plusRegular q u) (polePlus q u):=
    continuous_ratio_at (fun z:ℂ=>32*(q:ℂ)^2*numFactor q z^2) (plusRegDen q u) (polePlus q u) C T K
  have L:Tendsto (plusRegular q u) (𝓝[≠] (polePlus q u)) (𝓝 (plusRegular q u (polePlus q u))):=W.tendsto.mono_left nhdsWithin_le_nhds
  rw [plusReg_at] at L
  apply L.congr'
  filter_upwards [(T.continuousAt.eventually_ne K).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z Z J
  change z≠polePlus q u at J
  unfold plusRegular rationalKernel
  rw [original_den_factor _ _ _ U]
  field_simp [Z,sub_ne_zero.mpr J]
  ring
theorem kernel_even_rank(Q z:ℂ):rationalKernel (-Q) z=rationalKernel Q z:=by
  unfold rationalKernel numFactor A D R
  have A1:(z-I*(-Q-1))/2=(z+I*(Q+1))/2:=by ring
  have A2:(z+I*(-Q-1))/2=(z-I*(Q+1))/2:=by ring
  have A3:(z+I*(-Q+1))/2=(z-I*(Q-1))/2:=by ring
  have A4:(z-I*(-Q+1))/2=(z+I*(Q-1))/2:=by ring
  rw [A1,A2,A3,A4,neg_sq]
  ring
theorem P_conj(z:ℂ):P (conj z)=conj (P z):=by unfold P;simp [map_mul,map_sub,map_add,map_pow,map_div₀,map_ofNat]
theorem denominator_conj(q:ℝ)(z:ℂ):conj (R q z)=R q (conj z):=by
  unfold R
  simp only [map_mul,←P_conj,map_div₀,map_sub,map_add,map_one,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
  rw [show (conj z-(-I)*((q:ℂ)-1))/2=(conj z+I*((q:ℂ)-1))/2 by ring,
    show (conj z+(-I)*((q:ℂ)-1))/2=(conj z-I*((q:ℂ)-1))/2 by ring,
    show (conj z+(-I)*((q:ℂ)+1))/2=(conj z-I*((q:ℂ)+1))/2 by ring,
    show (conj z-(-I)*((q:ℂ)+1))/2=(conj z+I*((q:ℂ)+1))/2 by ring]
  ring
theorem kernel_conj(q:ℝ)(z:ℂ):conj (rationalKernel q z)=rationalKernel q (conj z):=by
  unfold rationalKernel
  simp only [map_div₀,map_mul,map_pow,map_ofNat,Complex.conj_ofReal,denominator_conj]
  have E:conj (D q z)=D q (conj z):=by unfold D;simp
  have F:conj (numFactor q z)=numFactor q (conj z):=by unfold numFactor A D;simp only [map_sub,map_add,map_div₀,map_mul,map_pow,map_ofNat,Complex.conj_ofReal]
  rw [F,E]
def poleMinus(Q u:ℂ):ℂ:=2*u+I*(Q-1)
def minusRes(q:ℝ)(i:Fin 4):ℂ:=conj (plusRes (-(q:ℂ)) (root4 i))
theorem root_conj_self(i:Fin 4):conj (root4 i)=root4 i:=by
  apply Complex.ext <;> simp [physical_real i,Complex.conj_im]
theorem pole_reflect(q:ℝ)(i:Fin 4):conj (polePlus (-(q:ℂ)) (root4 i))=poleMinus q (root4 i):=by
  unfold polePlus poleMinus
  simp only [map_add,map_mul,map_neg,map_one,map_ofNat,Complex.conj_ofReal,Complex.conj_I,root_conj_self]
  ring
theorem actual_minus_residue(q:ℝ)(N:1<q)(i:Fin 4):
    Tendsto (fun z:ℂ=>(z-poleMinus q (root4 i))*rationalKernel q z)
      (𝓝[≠] (poleMinus q (root4 i))) (𝓝 (minusRes q i)):=by
  let p:=polePlus (-(q:ℂ)) (root4 i)
  have A:conj p=poleMinus q (root4 i):=pole_reflect q i
  have T:Tendsto (fun z:ℂ=>conj z) (𝓝[≠] (conj p)) (𝓝[≠] p):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (Complex.continuous_conj.continuousAt (x:=conj p)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z Z
      change conj z≠p
      intro H
      apply Z
      simpa using congrArg conj H
  have L:=actual_plus_residue (-q) (by linarith) (by linarith) i
  have W:=Complex.continuous_conj.continuousAt.tendsto.comp (L.comp T)
  change Tendsto (fun z:ℂ=>conj ((conj z-p)*rationalKernel (-(q:ℂ)) (conj z))) (𝓝[≠] (conj p)) (𝓝 (minusRes q i)) at W
  rw [A] at W
  apply W.congr'
  apply Eventually.of_forall
  intro z
  change conj ((conj z-p)*rationalKernel (-(q:ℂ)) (conj z))=(z-poleMinus q (root4 i))*rationalKernel q z
  rw [kernel_even_rank,map_mul,map_sub,Complex.conj_conj,kernel_conj,Complex.conj_conj,A]
end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.actual_plus_residue
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.actual_minus_residue
