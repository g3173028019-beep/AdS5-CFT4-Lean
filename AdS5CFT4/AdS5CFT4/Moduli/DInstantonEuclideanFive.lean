import AdS5CFT4.Moduli.D3RRStress
import Mathlib.Data.Complex.Basic
/-! Euclidean AdS₅×S⁵ five-form continuation in the same actual oriented
exterior basis used by the Lorentzian IIB background. The five-form
is complex, with F5=f(vol_S+i vol_A), star F5=i F5. Its Einstein
contraction is complex-bilinear (not a Hermitian norm), keeping the
negative external and positive internal Ricci sources. -/
noncomputable section
namespace AdS5CFT4.Moduli.IIB.DualInstanton.EuclideanFive
open Finset RR
open scoped BigOperators
abbrev CForm(k:ℕ):=RR.Sub k→ℂ

def unitVol {k:ℕ}(S:RR.Sub k):CForm k:=fun J=>if J=S then 1 else 0
def wedgeTopC(a b:CForm 5):ℂ:=∑S:RR.Sub 5,(RR.shuffle S.1 (RR.comp5 S).1:ℂ)*a S*b (RR.comp5 S)
def innerC {k:ℕ}(a b:CForm k):ℂ:=∑S,a S*b S

theorem wedge_unit(a:CForm 5)(J:RR.Sub 5):wedgeTopC a (unitVol J)=(RR.shuffle (RR.comp5 J).1 J.1:ℂ)*a (RR.comp5 J):=by
  have iff (S:RR.Sub 5):RR.comp5 S=J↔S=RR.comp5 J:=by
    constructor <;>intro e
    · rw [←e,RR.involute]
    · rw [e,RR.involute]
  simp [wedgeTopC,unitVol,iff,mul_ite,RR.involute]

theorem inner_unit {k:ℕ}(a:CForm k)(J:RR.Sub k):innerC a (unitVol J)=a J:=by simp [innerC,unitVol,mul_ite]

def euFive(f:ℝ):CForm 5:=fun S=>(f:ℂ)*(unitVol RR.S5 S+Complex.I*unitVol RR.A5 S)

theorem genuine_complex_selfdual(f:ℝ)(a:CForm 5):wedgeTopC a (fun S=>Complex.I*euFive f S)=innerC a (euFive f):=by
  have l:wedgeTopC a (fun S=>Complex.I*euFive f S)=Complex.I*(f:ℂ)*(wedgeTopC a (unitVol RR.S5)+Complex.I*wedgeTopC a (unitVol RR.A5)):=by
    unfold wedgeTopC euFive
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _;ring
  have r:innerC a (euFive f)=(f:ℂ)*(innerC a (unitVol RR.S5)+Complex.I*innerC a (unitVol RR.A5)):=by
    unfold innerC euFive
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _;ring
  rw [l,r,wedge_unit,wedge_unit,inner_unit,inner_unit,RR.comp_A,RR.comp_S,RR.orientation.1,RR.orientation.2.1]
  push_cast
  have ii:Complex.I^2= -1:=Complex.I_sq
  ring_nf
  rw [ii]
  ring

def interiorC(i:RR.IX)(F:CForm 5):CForm 4:=fun J=>
  if h:i∈J.1 then 0 else (RR.insSign i J:ℂ)*F ⟨insert i J.1,by simp [J.2,h]⟩
def euWeight(i:RR.IX):ℂ:=if i∈RR.aSet then Complex.I else 1

theorem euInterior_exact(f:ℝ)(i:RR.IX)(J:RR.Sub 4):interiorC i (euFive f) J=
    if J=RR.omitted i then (RR.insSign i (RR.omitted i):ℂ)*euWeight i*f else 0:=by
  by_cases inJ:i∈J.1
  · have ne:J≠RR.omitted i:=by intro h;rw [h] at inJ;exact (RR.omitted_check i).1 inJ
    simp [interiorC,inJ,ne]
  let S:RR.Sub 5:=⟨insert i J.1,by simp [J.2,inJ]⟩
  have im:i∈S.1:=mem_insert_self _ _
  have er:S.1.erase i=J.1:=Finset.erase_insert inJ
  have iff:J=RR.omitted i↔S.1=RR.block i:=by
    constructor
    · intro h;change insert i J.1=RR.block i;rw [h,(RR.omitted_check i).2]
    · intro h;apply Subtype.ext;rw [←er,h];rfl
  have part:i∈RR.sSet↔i∉RR.aSet:=Finset.mem_compl
  change (if _h:i∈J.1 then 0 else _) = _
  rw [dif_neg inJ]
  change (RR.insSign i J:ℂ)*euFive f S=_
  by_cases ai:i∈RR.aSet
  · have ne:S≠RR.S5:=by intro h;rw [h] at im;exact (part.mp im) ai
    have eq:S=RR.A5↔J=RR.omitted i:=by rw [iff];simp [Subtype.ext_iff,S,RR.block,ai,RR.A5]
    by_cases h:J=RR.omitted i <;>simp [euFive,unitVol,ne,eq,h,euWeight,ai] <;>ring
  · have ne:S≠RR.A5:=by intro h;rw [h] at im;exact ai im
    have eq:S=RR.S5↔J=RR.omitted i:=by rw [iff];simp [Subtype.ext_iff,S,RR.block,ai,RR.S5]
    by_cases h:J=RR.omitted i <;>simp [euFive,unitVol,ne,eq,h,euWeight,ai] <;>ring

def euEinsteinSource(f:ℝ)(i j:RR.IX):ℂ:=((Fintype.card (Equiv.Perm (Fin 4)):ℕ):ℂ)*innerC (interiorC i (euFive f)) (interiorC j (euFive f))/96

theorem eu_source_exact(f:ℝ)(i j:RR.IX):euEinsteinSource f i j=if i=j then (RR.orientWeight i:ℂ)*(f:ℂ)^2/4 else 0:=by
  have card:Fintype.card (Equiv.Perm (Fin 4))=24:=by rw [Fintype.card_perm];decide
  simp only [euEinsteinSource,card,innerC,euInterior_exact]
  by_cases e:i=j
  · subst j
    simp [mul_ite,ite_mul]
    have sq:(RR.insSign i (RR.omitted i):ℂ)^2=1:=by
      unfold RR.insSign
      push_cast
      rw [←pow_mul,Nat.mul_comm,pow_mul]
      norm_num
    have eq:euWeight i^2=(RR.orientWeight i:ℂ):=by
      by_cases h:i∈RR.aSet <;>simp [euWeight,RR.orientWeight,h,Complex.I_sq]
    calc _=(RR.insSign i (RR.omitted i):ℂ)^2*euWeight i^2*(f:ℂ)^2/4:=by ring
      _=_:=by rw [sq,eq,one_mul]
  · have ne:RR.omitted i≠RR.omitted j:=fun h=>e (RR.omitted_injective h)
    simp [mul_ite,ite_mul,e,ne,ne.symm]
#print axioms genuine_complex_selfdual
#print axioms eu_source_exact
end AdS5CFT4.Moduli.IIB.DualInstanton.EuclideanFive
