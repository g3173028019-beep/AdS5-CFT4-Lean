import AdS5CFT4.Perturbative.S4MirrorOneComplexPartial
/-! # True four upper dynamical poles for Q=1
The actual rational complex kernel is decomposed into the central
piece and four simple shifted root atoms. For each distinct upper
root, a punctured-neighborhood limit gives its genuine coefficient,
while every other term is locally continuous. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Filter Finset Polynomial
open scoped Topology BigOperators

def dynMode:Fin 4→ℝ:= ![2*aHi,-(2*aHi),2*aLo,-(2*aLo)]
def dynPole(i:Fin 4):ℂ:=(dynMode i:ℂ)+2*I
def atomDen(a:ℝ)(z:ℂ):ℂ:=(z-a)^2+4
def atomReg(a:ℝ)(z:ℂ):ℂ:=((shiftC a:ℂ)*(z-a)+(shiftD (a^2):ℂ))/(z-a+2*I)

theorem dynMode_injective:Function.Injective dynMode:=by
  intro i j H
  have P:=hiLo_pos.1
  have L:=hiLo_pos.2
  fin_cases i <;>fin_cases j <;>simp [dynMode] at H ⊢ <;>linarith
theorem dynPole_im(i:Fin 4):(dynPole i).im=2:=by simp [dynPole,Complex.mul_im]
theorem dynPole_re(i:Fin 4):(dynPole i).re=dynMode i:=by simp [dynPole,Complex.mul_re]
theorem atomDen_factor(a:ℝ)(q:ℂ):atomDen a q=(q-((a:ℂ)+2*I))*(q-a+2*I):=by
  unfold atomDen
  ring_nf
  rw [I_sq]
  ring

theorem dyn_center_ne(i:Fin 4):dynPole i^2+1≠0:=by
  rw [show dynPole i^2+1=(dynPole i-I)*(dynPole i+I) by ring_nf;rw [I_sq];ring]
  apply mul_ne_zero
  · intro H;have E:=congrArg Complex.im H
    norm_num [dynPole_im,Complex.sub_im] at E
  · intro H;have E:=congrArg Complex.im H
    norm_num [dynPole_im,Complex.add_im] at E

theorem dyn_reg_ne(i j:Fin 4):dynPole i-(dynMode j:ℂ)+2*I≠0:=by
  intro H
  have E:=congrArg Complex.im H
  norm_num [dynPole_im,Complex.add_im,Complex.sub_im,Complex.mul_im] at E

theorem dyn_other_ne {i j:Fin 4}(H:j≠i):atomDen (dynMode j) (dynPole i)≠0:=by
  rw [atomDen_factor]
  apply mul_ne_zero _ (dyn_reg_ne i j)
  intro E
  have N:=congrArg Complex.re E
  simp [dynPole_re,Complex.sub_re,Complex.add_re,Complex.mul_re] at N
  apply H
  apply dynMode_injective
  linarith

theorem one_mode_expansion(q:ℂ)(D0:q^2+1≠0)(N:∀j:Fin 4,atomDen (dynMode j) q≠0):
    oneKernel q=centralC q+∑j:Fin 4,atom (dynMode j) q:=by
  have A:atomDen (2*aHi) q≠0:=N 0
  have B:(q+(2*aHi:ℝ))^2+4≠0:=by simpa [atomDen,dynMode] using N 1
  have C:atomDen (2*aLo) q≠0:=N 2
  have D:(q+(2*aLo:ℝ))^2+4≠0:=by simpa [atomDen,dynMode] using N 3
  have U:rpairC rootU (q^2)≠0:=by rw [←rootU_eq,pair_complex_shift];exact mul_ne_zero A B
  have V:rpairC rootV (q^2)≠0:=by rw [←rootV_eq,pair_complex_shift];exact mul_ne_zero C D
  have a:2*aHi≠0:=by nlinarith [hiLo_pos.1,hiLo_pos.2]
  have b:2*aLo≠0:=by linarith [hiLo_pos.1]
  rw [one_complex_partial q D0 U V,←rootU_eq,←rootV_eq,pair_atoms a q A B,pair_atoms b q C D]
  simp [Fin.sum_univ_four,dynMode]
  <;>ring

theorem centerC_contAt {q:ℂ}(D0:q^2+1≠0):ContinuousAt centralC q:=by
  unfold centralC centralNC
  have H:Continuous (fun z:ℂ=>aeval (z^2) oneCentralPoly):=by
    simp only [oneCentralPoly,map_add,map_sub,map_mul,map_pow,map_one,Polynomial.aeval_C,Polynomial.aeval_X]
    fun_prop
  exact H.continuousAt.div (by fun_prop) (pow_ne_zero 4 D0)

theorem atom_contAt {a:ℝ}{q:ℂ}(N:atomDen a q≠0):ContinuousAt (atom a) q:=by
  unfold atom
  fun_prop (disch := exact N)

theorem atom_regular {a:ℝ}{q:ℂ}(N:atomDen a q≠0):
    (q-((a:ℂ)+2*I))*atom a q=atomReg a q:=by
  rw [atomDen_factor] at N
  unfold atom atomReg
  change (q-((a:ℂ)+2*I))*(_ /(atomDen a q))=_
  rw [atomDen_factor]
  field_simp [left_ne_zero_of_mul N,right_ne_zero_of_mul N] <;>ring

def remaining(i:Fin 4)(q:ℂ):ℂ:=centralC q+∑j∈univ.erase i,atom (dynMode j) q

theorem remain_cont(i:Fin 4):ContinuousAt (remaining i) (dynPole i):=by
  unfold remaining
  apply (centerC_contAt (dyn_center_ne i)).add
  have H:∀j∈(univ.erase i:Finset (Fin 4)),ContinuousAt (atom (dynMode j)) (dynPole i):=
    fun j hj=>atom_contAt (dyn_other_ne (mem_erase.mp hj).1)
  have J:∀s:Finset (Fin 4),(∀j∈s,ContinuousAt (atom (dynMode j)) (dynPole i))→
      ContinuousAt (fun q:ℂ=>∑j∈s,atom (dynMode j) q) (dynPole i):=by
    intro s
    induction s using Finset.induction_on with
    | empty=>intro _;simpa using (continuousAt_const : ContinuousAt (fun _:ℂ=>(0:ℂ)) (dynPole i))
    | @insert j s N IH=>
      intro K
      simp only [sum_insert N]
      exact (K j (mem_insert_self _ _)).add (IH (fun k hk=>K k (mem_insert_of_mem hk)))
  exact J _ H

theorem dyn_den_near(i:Fin 4):
    ∀ᶠ q:ℂ in 𝓝[≠] (dynPole i),∀j:Fin 4,atomDen (dynMode j) q≠0:=by
  apply eventually_all.mpr
  intro j
  by_cases E:j=i
  · subst j
    have C:Continuous (fun q:ℂ=>q-(dynMode i:ℂ)+2*I):=by fun_prop
    have N:=C.continuousAt.eventually_ne (dyn_reg_ne i i)
    filter_upwards [N.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with q A B
    rw [atomDen_factor]
    exact mul_ne_zero (sub_ne_zero.mpr B) A
  · have C:Continuous (atomDen (dynMode j)):=by unfold atomDen;fun_prop
    exact (C.continuousAt.eventually_ne (dyn_other_ne E)).filter_mono nhdsWithin_le_nhds

def localRegular(i:Fin 4)(q:ℂ):ℂ:=atomReg (dynMode i) q+(q-dynPole i)*remaining i q
def dynRes(i:Fin 4):ℂ:=((shiftC (dynMode i):ℂ)*(2*I)+(shiftD ((dynMode i)^2):ℂ))/(4*I)

theorem dynReg_at(i:Fin 4):localRegular i (dynPole i)=dynRes i:=by
  unfold localRegular atomReg dynRes
  rw [sub_self,zero_mul,add_zero]
  unfold dynPole
  rw [show (dynMode i:ℂ)+2*I-dynMode i=2*I by ring,show 2*I+2*I=4*I by ring]

theorem actual_dyn_residue(i:Fin 4):
    Tendsto (fun q:ℂ=>(q-dynPole i)*oneKernel q) (𝓝[≠] (dynPole i)) (𝓝 (dynRes i)):=by
  have A:ContinuousAt (atomReg (dynMode i)) (dynPole i):=by
    unfold atomReg
    fun_prop (disch := exact dyn_reg_ne i i)
  have C:ContinuousAt (localRegular i) (dynPole i):=by
    unfold localRegular
    exact A.add ((continuousAt_id.sub continuousAt_const).mul (remain_cont i))
  have T:Tendsto (localRegular i) (𝓝[≠] (dynPole i)) (𝓝 (localRegular i (dynPole i))):=C.tendsto.mono_left nhdsWithin_le_nhds
  rw [dynReg_at] at T
  refine T.congr' ?_
  have D:Continuous (fun q:ℂ=>q^2+1):=by fun_prop
  filter_upwards [(D.continuousAt.eventually_ne (dyn_center_ne i)).filter_mono nhdsWithin_le_nhds,
    dyn_den_near i] with q D0 N
  rw [one_mode_expansion q D0 N]
  unfold localRegular remaining
  rw [←sum_erase_add _ _ (mem_univ i)]
  rw [←atom_regular (N i)]
  unfold dynPole
  ring

end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.actual_dyn_residue
