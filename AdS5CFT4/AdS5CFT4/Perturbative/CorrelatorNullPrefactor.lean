import AdS5CFT4.Perturbative.CorrelatorNullTreeWick
import AdS5CFT4.Perturbative.FourMassCutDiscriminant
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Actual harmonic alternating half-BPS numerator of
Eden–Korchemsky–Sokatchev arXiv:1007.3246v3 Eq.(5.7).
The dimension-four polynomial R is not divided by st.
Use the common Lorentz dual coordinate distance convention.
The one-loop physical coefficient is addressed separately. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CorrelatorNull
open FourMass Finset
abbrev X:=Fin 4→V ℂ
abbrev Harm:=Fin 4→Fin 2→ℂ
def angleH(h:Harm)(i j:Fin 4):ℂ:=h i 0*h j 1-h i 1*h j 0
def HP(h:Harm):ℂ:=angleH h 0 1*angleH h 1 2*angleH h 2 3*angleH h 3 0
def adj(x:X):ℂ:=a x*b x*c x*d x

theorem angleH_swap(h:Harm)(i j:Fin 4):angleH h j i= -angleH h i j:=by
  unfold angleH;ring

def edgeCov(h:Harm)(x:X)(κ:ℂ)(e:Bool×Bool):ℂ:=
  let i:Fin 4:=if e.1 then 2 else 0
  let j:Fin 4:=if e.2 then 3 else 1
  κ*angleH h i j/FourMass.dist (x i) (x j)

theorem born_physical(h:Harm)(x:X)(κ:ℂ)(n:ℕ):
    born (edgeCov h x κ) n=(n:ℂ)*κ^4*HP h/adj x:=by
  rw [connected_born,Fintype.prod_prod_type]
  simp [Fintype.prod_bool,edgeCov,HP,adj,a,b,c,d]
  rw [angleH_swap h 3 0,angleH_swap h 1 2,
    FourMass.dist_symm (x 0) (x 3),FourMass.dist_symm (x 2) (x 1)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def Rpoly(h:Harm)(x:X):ℂ:=
    (angleH h 0 1)^2*(angleH h 2 3)^2*d x*b x+
    (angleH h 0 3)^2*(angleH h 1 2)^2*a x*c x+
    HP h*(sInv x*tInv x-a x*c x-d x*b x)

def nullEdge(x:X):Prop:=a x=0∧b x=0∧c x=0∧d x=0

theorem null_R(h:Harm)(x:X)(N:nullEdge x):
    Rpoly h x=HP h*(sInv x*tInv x):=by
  obtain ⟨a0,b0,c0,d0⟩:=N
  simp [Rpoly,a0,b0,c0,d0]

theorem null_prefactor(h:Harm)(x:X)(N:nullEdge x)(H:HP h≠0):
    Rpoly h x/HP h=sInv x*tInv x:=by
  rw [null_R h x N]
  field_simp [H]

#print axioms born_physical
#print axioms null_prefactor
end AdS5CFT4.Perturbative.CorrelatorNull
