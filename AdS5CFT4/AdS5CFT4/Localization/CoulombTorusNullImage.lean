import AdS5CFT4.Localization.CoulombTorusKernelJets
/-! Actual rank-four traceless angular numerator in eight real
dimensions. A null complex polarization ε contracts the
symmetric traceless rank-four tensor with (ε·X)^4. The literal
coordinate derivative under each independent shift has a
vanishing eight-dimensional Laplacian for each noncoincident
image. For highest SO(6) charge take ε supported on the six
noncompact coordinates. No fermionic Ward identity is inferred. -/
noncomputable section
open Complex Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.CoulombTorus.NullImage

abbrev Vec:=Fin 8→ℝ
abbrev Pol:=Fin 8→ℂ
def radiusSq(v:Vec):ℝ:=∑i:Fin 8,(v i)^2
def polDot(v:Vec)(ε:Pol):ℂ:=∑i:Fin 8,(v i:ℂ)*ε i
def rest(v:Vec)(i:Fin 8):ℝ:=radiusSq v-(v i)^2
def curve(v:Vec)(ε:Pol)(i:Fin 8)(t:ℝ):ℂ:=
  (polDot v ε+(t:ℂ)*ε i)^4*(powerKernel 7 (rest v i) (v i+t):ℂ)

theorem rest_nonneg(v:Vec)(i:Fin 8):0≤rest v i:=by
  unfold rest radiusSq
  rw [←Finset.sum_erase_add _ _ (by simp: i∈(univ:Finset (Fin 8)))]
  have H:0≤∑j∈(univ:Finset (Fin 8)).erase i,(v j)^2:=sum_nonneg (fun _ _=>sq_nonneg _)
  linarith

theorem centerD(v:Vec)(i:Fin 8):rest v i+(v i)^2=radiusSq v:=by unfold rest;ring

def first(v:Vec)(ε:Pol)(i:Fin 8)(t:ℝ):ℂ:=
  4*(polDot v ε+(t:ℂ)*ε i)^3*ε i*(powerKernel 7 (rest v i) (v i+t):ℂ)+
  (polDot v ε+(t:ℂ)*ε i)^4*(jet 7 (rest v i) (v i+t):ℂ)
def second(v:Vec)(ε:Pol)(i:Fin 8)(t:ℝ):ℂ:=
  12*(polDot v ε+(t:ℂ)*ε i)^2*(ε i)^2*(powerKernel 7 (rest v i) (v i+t):ℂ)+
  8*(polDot v ε+(t:ℂ)*ε i)^3*ε i*(jet 7 (rest v i) (v i+t):ℂ)+
  (polDot v ε+(t:ℂ)*ε i)^4*(jet2 7 (rest v i) (v i+t):ℂ)

theorem linear_jet(v:Vec)(ε:Pol)(i:Fin 8)(t:ℝ):
    HasDerivAt (fun u:ℝ=>polDot v ε+(u:ℂ)*ε i) (ε i) t:=by
  have H:HasDerivAt (fun u:ℝ=>(u:ℂ)) 1 t:=by simpa using (hasDerivAt_id' t).ofReal_comp
  simpa using (H.mul_const (ε i)).const_add (polDot v ε)

theorem scalar_jet(v:Vec)(i:Fin 8)(t:ℝ)(H:0 < rest v i+(v i+t)^2):
    HasDerivAt (fun u:ℝ=>(powerKernel 7 (rest v i) (v i+u):ℂ))
      (jet 7 (rest v i) (v i+t):ℂ) t:=by
  have A:=kernel_jet H
  have B:=A.comp t ((hasDerivAt_id' t).const_add (v i))
  simpa [Function.comp_def] using B.ofReal_comp

theorem scalar_jet2(v:Vec)(i:Fin 8)(t:ℝ)(H:0 < rest v i+(v i+t)^2):
    HasDerivAt (fun u:ℝ=>(jet 7 (rest v i) (v i+u):ℂ))
      (jet2 7 (rest v i) (v i+t):ℂ) t:=by
  have A:=kernel_jet2 H
  have B:=A.comp t ((hasDerivAt_id' t).const_add (v i))
  simpa [Function.comp_def] using B.ofReal_comp

theorem image_jet(v:Vec)(ε:Pol)(i:Fin 8)(t:ℝ)(H:0 < rest v i+(v i+t)^2):
    HasDerivAt (curve v ε i) (first v ε i t) t:=by
  have A:=((linear_jet v ε i t).pow 4).mul (scalar_jet v i t H)
  apply A.congr_deriv
  simp only [first,Nat.cast_ofNat,Nat.reduceSub,Pi.pow_apply]

theorem image_jet2(v:Vec)(ε:Pol)(i:Fin 8)(t:ℝ)(H:0 < rest v i+(v i+t)^2):
    HasDerivAt (first v ε i) (second v ε i t) t:=by
  have L:=linear_jet v ε i t
  have A:=(((L.pow 3).const_mul 4).mul_const (ε i)).mul (scalar_jet v i t H)
  have B:=(L.pow 4).mul (scalar_jet2 v i t H)
  apply (A.add B).congr_deriv
  simp only [second,Nat.cast_ofNat,Nat.reduceSub,Pi.pow_apply]
  ring

theorem actual_second(v:Vec)(ε:Pol)(V:0 < radiusSq v)(i:Fin 8):
    deriv (deriv (curve v ε i)) 0=second v ε i 0:=by
  have H:0 < rest v i+(v i+0)^2:=by simpa [centerD] using V
  have C:Continuous (fun t:ℝ=>rest v i+(v i+t)^2):=by fun_prop
  have D:ContinuousAt (fun t:ℝ=>rest v i+(v i+t)^2) 0:=C.continuousAt
  have E:∀ᶠt:ℝ in 𝓝 0,0 < rest v i+(v i+t)^2:=D.eventually (lt_mem_nhds H)
  have J:deriv (curve v ε i)=ᶠ[𝓝 (0:ℝ)]first v ε i:=by
    filter_upwards [E] with t T
    exact (image_jet v ε i t T).deriv
  exact ((image_jet2 v ε i 0 H).congr_of_eventuallyEq J).deriv

theorem laplacian_zero(v:Vec)(ε:Pol)(V:0 < radiusSq v)(N:∑i:Fin 8,(ε i)^2=0):
    (∑i:Fin 8,deriv (deriv (curve v ε i)) 0)=0:=by
  simp_rw [actual_second v ε V]
  unfold second powerKernel jet jet2
  simp only [Complex.ofReal_zero,zero_mul,add_zero,centerD,Nat.cast_ofNat,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_neg]
  push_cast
  have H:(radiusSq v:ℂ)≠0:=Complex.ofReal_ne_zero.mpr V.ne'
  have Z:∑i:Fin 8,(ε i)*(v i:ℂ)=polDot v ε:=by
    unfold polDot;apply sum_congr rfl;intro i _;ring
  have Q:∑i:Fin 8,(v i:ℂ)^2=(radiusSq v:ℂ):=by unfold radiusSq;push_cast;rfl
  have P:∀i:Fin 8,(12:ℂ)*polDot v ε^2*ε i^2*(1/(radiusSq v:ℂ)^7)+
      8*polDot v ε^3*ε i*(-2*7*(v i:ℂ)/(radiusSq v:ℂ)^8)+
      polDot v ε^4*(-2*7/(radiusSq v:ℂ)^8+4*7*(7+1)*(v i:ℂ)^2/(radiusSq v:ℂ)^9)=
      (12*polDot v ε^2/(radiusSq v:ℂ)^7)*ε i^2+
      (-112*polDot v ε^3/(radiusSq v:ℂ)^8)*(ε i*(v i:ℂ))+
      (-14*polDot v ε^4/(radiusSq v:ℂ)^8)+
      (224*polDot v ε^4/(radiusSq v:ℂ)^9)*(v i:ℂ)^2:=by
    intro i;ring
  simp_rw [P,sum_add_distrib,←mul_sum,N,Z,Q,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [H]
  <;>ring

#print axioms actual_second
#print axioms laplacian_zero
end AdS5CFT4.Localization.CoulombTorus.NullImage
