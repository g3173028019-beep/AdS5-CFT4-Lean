import AdS5CFT4.Localization.TwistedBetheGridLattice
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! Actual finite Fourier characters of every r=0 rectangular
Bethe grid, including composite ranks. Each of the genuine
color-block directional derivatives is a convolution Laplacian;
its exact diagonalization does not assume any eigenvalue nonzero. -/
noncomputable section
open Complex Finset AddChar ZMod Matrix
namespace AdS5CFT4.Localization.TwistedBethe
variable {m n:ℕ}[NeZero m][NeZero n]
abbrev G:=GridGroup m n

def character (a p:G (m:=m) (n:=n)):ℂ:=
  stdAddChar (a.1*p.1)*stdAddChar (a.2*p.2)
theorem character_add (a p q:G (m:=m) (n:=n)):
    character a (p+q)=character a p*character a q:=by
  unfold character
  simp only [Prod.fst_add,Prod.snd_add,mul_add,map_add_eq_mul]
  ring
theorem character_symm (a p:G (m:=m) (n:=n)):character a p=character p a:=by
  unfold character;rw [mul_comm a.1 p.1,mul_comm a.2 p.2]
theorem character_add_mode (a b p:G (m:=m) (n:=n)):character (a+b) p=character a p*character b p:=by
  rw [character_symm,character_add,character_symm p a,character_symm p b]
theorem character_zero (p:G (m:=m) (n:=n)):character 0 p=1:=by simp [character]
theorem character_nonzero (a p:G (m:=m) (n:=n)):character a p≠0:=by
  intro H
  have E:=character_add_mode a (-a) p
  rw [add_neg_cancel,character_zero,H,zero_mul] at E
  exact one_ne_zero E

def convLap (w v:G (m:=m) (n:=n)→ℂ)(p:G (m:=m) (n:=n)):ℂ:=∑g,w g*(v p-v (p+g))
def eigen (w:G (m:=m) (n:=n)→ℂ)(a:G (m:=m) (n:=n)):ℂ:=∑g,w g*(1-character a g)

theorem exact_convolution {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(B:∑a,δ a=1)(v:G (m:=m) (n:=n)→ℂ)(p:G (m:=m) (n:=n)):
    lap τ δ (physicalGrid τ) v p=convLap (fun g↦L τ δ (groupPoint τ g)) v p:=by
  unfold lap convLap
  rw [show (∑q:G (m:=m) (n:=n),L τ δ (physicalGrid τ q-physicalGrid τ p)*(v p-v q))=
      ∑g:G (m:=m) (n:=n),L τ δ (physicalGrid τ (p+g)-physicalGrid τ p)*(v p-v (p+g)) by
    exact (Equiv.sum_comp (Equiv.addLeft p) (fun q↦L τ δ (physicalGrid τ q-physicalGrid τ p)*(v p-v q))).symm]
  simp_rw [physical_weight_shift T δ B]

theorem eigen_equation (w:G (m:=m) (n:=n)→ℂ)(a p:G (m:=m) (n:=n)):
    convLap w (character a) p=eigen w a*character a p:=by
  unfold convLap eigen
  rw [sum_mul]
  apply sum_congr rfl;intro g _
  rw [character_add]
  ring

theorem physical_eigen {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(B:∑a,δ a=1)(a p:G (m:=m) (n:=n)):
    lap τ δ (physicalGrid τ) (character a) p=
      eigen (fun g↦L τ δ (groupPoint τ g)) a*character a p:=by
  rw [exact_convolution T δ B,eigen_equation]

theorem mode_zero (w:G (m:=m) (n:=n)→ℂ):eigen w 0=0:=by simp [eigen,character_zero]

theorem one_char_sum {k:ℕ}[NeZero k](a:ZMod k):
    (∑p:ZMod k,stdAddChar (a*p))=if a=0 then (k:ℂ) else 0:=by
  split_ifs with H
  · simp [H,ZMod.card]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar k H)

theorem group_char_sum (a:G (m:=m) (n:=n)):
    (∑p:G (m:=m) (n:=n),character a p)=if a=0 then (m:ℂ)*(n:ℂ) else 0:=by
  unfold character
  rw [Fintype.sum_prod_type]
  simp only [←mul_sum,one_char_sum]
  rw [←sum_mul,one_char_sum]
  rcases a with ⟨a,b⟩
  by_cases A:a=0 <;> by_cases B:b=0 <;> simp [A,B,Prod.ext_iff]

def Fmat : Matrix (G (m:=m) (n:=n)) (G (m:=m) (n:=n)) ℂ:=fun p a↦character a p
def IFmat : Matrix (G (m:=m) (n:=n)) (G (m:=m) (n:=n)) ℂ:=fun a p↦character (-a) p/((m:ℂ)*(n:ℂ))
theorem physical_fourier_left (m n:ℕ)[NeZero m][NeZero n]:
    IFmat (m:=m) (n:=n)*Fmat=1:=by
  ext a b
  rw [Matrix.mul_apply]
  unfold IFmat Fmat
  have E:∀p:G (m:=m) (n:=n),character (-a) p/((m:ℂ)*(n:ℂ))*character b p=
    character (b-a) p/((m:ℂ)*(n:ℂ)):=by
    intro p
    rw [sub_eq_add_neg,character_add_mode]
    ring
  simp_rw [E]
  rw [←sum_div,group_char_sum]
  have D:(m:ℂ)*(n:ℂ)≠0:=mul_ne_zero (by exact_mod_cast NeZero.ne m) (by exact_mod_cast NeZero.ne n)
  by_cases H:a=b
  · subst b;simp [D]
  · have H':b-a≠0:=sub_ne_zero.mpr (Ne.symm H)
    simp [Matrix.one_apply,H,H']

theorem physical_fourier_right (m n:ℕ)[NeZero m][NeZero n]:
    Fmat (m:=m) (n:=n)*IFmat=1:=by
  ext p q
  rw [Matrix.mul_apply]
  unfold IFmat Fmat
  have H:∀a:G (m:=m) (n:=n),character a p*(character (-a) q/((m:ℂ)*(n:ℂ)))=
      character (p-q) a/((m:ℂ)*(n:ℂ)):=by
    intro a
    rw [character_symm a p,character_symm (-a) q,sub_eq_add_neg,character_add_mode]
    have E:character q (-a)=character (-q) a:=by
      unfold character
      simp only [Prod.fst_neg,Prod.snd_neg,neg_mul,mul_neg]
    rw [E]
    ring
  simp_rw [H]
  rw [←sum_div,group_char_sum]
  have D:(m:ℂ)*(n:ℂ)≠0:=mul_ne_zero (by exact_mod_cast NeZero.ne m) (by exact_mod_cast NeZero.ne n)
  by_cases H:p=q
  · subst q;simp [D]
  · have H':p-q≠0:=sub_ne_zero.mpr H
    simp [Matrix.one_apply,H,H']
#print axioms physical_eigen
#print axioms physical_fourier_left
#print axioms physical_fourier_right
end AdS5CFT4.Localization.TwistedBethe
