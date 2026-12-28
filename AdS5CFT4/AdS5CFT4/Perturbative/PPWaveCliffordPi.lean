import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/-! # Actual transverse Clifford product in the four-mode exterior-spin module.
The occupation-sign representation is the concrete Jordan–Wigner form of
Clifford creation plus annihilation. The first four transverse gamma
matrices suffice for the RR mass matrix; their square and mutual
anticommutators are proved and their product preserves the 8-state
positive chirality space. -/
noncomputable section
namespace AdS5CFT4.Perturbative.PPWaveFermion
open Complex Finset
abbrev Bits:=Fin 4→Bool
abbrev Spin16:=Bits→ℂ
def parity (s:Bits):Bool:=s 0^^s 1^^s 2^^s 3
abbrev Chiral:={s:Bits // parity s=false}
def toggle (k:Fin 4) (s:Bits):Bits:=fun i=>if i=k then !(s i) else s i
theorem toggle_twice (k:Fin 4) (s:Bits):toggle k (toggle k s)=s:=by funext i;by_cases E:i=k <;>simp [toggle,E]
def sign (a:Bool):ℂ:=if a then -1 else 1
theorem sign_flip (a:Bool):sign (!a)=-sign a:=by cases a <;>norm_num [sign]
theorem sign_sq (a:Bool):sign a*sign a=1:=by cases a <;>norm_num [sign]
def γX (k:Fin 4) (u:Spin16):Spin16:=fun s=>(∏i∈univ.filter (·<k),sign (s i))*u (toggle k s)
def γY (k:Fin 4) (u:Spin16):Spin16:=fun s=>I*(∏i∈univ.filter (·<k),sign (s i))*sign (s k)*u (toggle k s)
theorem prefix_inv (k:Fin 4) (s:Bits):
    (∏i∈univ.filter (·<k),sign (toggle k s i))=∏i∈univ.filter (·<k),sign (s i):=by
  apply Finset.prod_congr rfl;intro i H
  have T:i<k:=(mem_filter.mp H).2
  simp [toggle,T.ne]
theorem prefix_sq (k:Fin 4) (s:Bits):
    (∏i∈univ.filter (·<k),sign (s i))*(∏i∈univ.filter (·<k),sign (s i))=1:=by rw [←Finset.prod_mul_distrib];simp [sign_sq]
theorem γXsquare (k:Fin 4) (u:Spin16):γX k (γX k u)=u:=by
  funext s;simp only [γX,prefix_inv,toggle_twice,←mul_assoc,prefix_sq,one_mul]
theorem pair_product (k:Fin 4) (u:Spin16) (s:Bits):
    γX k (γY k u) s= -I*sign (s k)*u s:=by
  simp only [γX,γY,prefix_inv,toggle_twice,show toggle k s k = !s k by simp [toggle],sign_flip]
  calc _=(-I)*((∏i∈univ.filter (·<k),sign (s i))*(∏i∈univ.filter (·<k),sign (s i)))*sign (s k)*u s:=by ring
       _=_:=by rw [prefix_sq,mul_one]
theorem γYsquare (k:Fin 4) (u:Spin16):γY k (γY k u)=u:=by
  funext s;simp only [γY,prefix_inv,toggle_twice,show toggle k s k = !s k by simp [toggle],sign_flip]
  calc _=-(I^2)*((∏i∈univ.filter (·<k),sign (s i))*(∏i∈univ.filter (·<k),sign (s i)))*(sign (s k)*sign (s k))*u s:=by ring
       _=_:=by rw [prefix_sq,sign_sq,Complex.I_sq];norm_num
theorem prefix_other (k l:Fin 4) (s:Bits) (H:k≠l):
    (∏i∈univ.filter (·<k),sign (toggle l s i))=
      if l<k then -(∏i∈univ.filter (·<k),sign (s i)) else ∏i∈univ.filter (·<k),sign (s i):=by
  by_cases L:l<k
  · rw [if_pos L,←Finset.mul_prod_erase (univ.filter (·<k)) (fun i=>sign (toggle l s i)) (mem_filter.mpr ⟨mem_univ _,L⟩),
      ←Finset.mul_prod_erase (univ.filter (·<k)) (fun i=>sign (s i)) (mem_filter.mpr ⟨mem_univ _,L⟩)]
    have J:(∏i∈(univ.filter (·<k)).erase l,sign (toggle l s i))=∏i∈(univ.filter (·<k)).erase l,sign (s i):=by
      apply prod_congr rfl;intro i I;simp [toggle,(mem_erase.mp I).1]
    rw [J];simp [toggle,sign_flip]
  · rw [if_neg L];apply prod_congr rfl;intro i I
    have E:i≠l:=by intro C;apply L;simpa [C] using (mem_filter.mp I).2
    simp [toggle,E]
theorem toggle_comm (k l:Fin 4) (s:Bits):toggle l (toggle k s)=toggle k (toggle l s):=by
  funext i;by_cases A:i=k <;>by_cases B:i=l <;>simp [toggle,A,B] <;>split <;>simp_all
theorem gammaX_anti (k l:Fin 4) (H:k≠l) (u:Spin16):γX k (γX l u)=fun s=> -γX l (γX k u) s:=by
  funext s;simp only [γX,prefix_other _ _ _ H.symm,prefix_other _ _ _ H,toggle_comm k l]
  rcases lt_or_gt_of_ne H with A|B
  · simp [A,not_lt_of_gt A];ring
  · simp [B,not_lt_of_gt B];ring
def rrPi (u:Spin16):Spin16:=γX 0 (γY 0 (γX 1 (γY 1 u)))
def piSign (s:Chiral):ℝ:=if s.1 0^^s.1 1 then 1 else -1
theorem actual_pi (u:Spin16) (s:Chiral):rrPi u s.1=(piSign s:ℂ)*u s.1:=by
  unfold rrPi;rw [pair_product,pair_product]
  unfold piSign sign
  cases A:s.1 0 <;>cases B:s.1 1 <;>simp [A,B] <;>ring_nf <;>simp [Complex.I_sq]
theorem eight_chiral:Fintype.card Chiral=8:=by decide
theorem piSquare (s:Chiral):piSign s^2=1:=by unfold piSign;split <;>norm_num
end AdS5CFT4.Perturbative.PPWaveFermion
#print axioms AdS5CFT4.Perturbative.PPWaveFermion.actual_pi
