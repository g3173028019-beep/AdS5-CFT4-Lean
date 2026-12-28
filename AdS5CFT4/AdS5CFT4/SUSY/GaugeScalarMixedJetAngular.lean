import AdS5CFT4.SUSY.GaugeScalarMixedAngular
/-! Physical one-derivative noncompact extension of the
mixed F⁺Z / two-gaugino harmonic cut, total a₁³ b₁ c₃ c₄.
There are eight true central-charge-zero placements. All
64 angular coefficients are from the measured rational
integral; no matrix ansatz or propagation of spectra. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.GaugeScalarMixed
open AdS5CFT4.Perturbative.HarmonicCut
open AdS5CFT4.Perturbative.HarmonicCut.SL21 (angularRat angularRat_real physicalBool physicalBool_true sum_smul_const six_sites)
set_option backward.isDefEq.respectTransparency false
def jetPacket(p q n r s t:Bool):List Leg:=[(p,.a 0),(q,.a 0),(n,.a 0),(r,.b 0),(s,.c 2),(t,.c 3)]
def jetWord(r s t:Bool):List Leg:=jetPacket (!s) (!t) r r s t
def jetState(r s t:Bool):Graded:=val (jetWord r s t)
lemma jet_physical(r s t:Bool):physical (jetWord r s t):=by
 cases r<;>cases s<;>cases t<;>norm_num [physical,jetWord,jetPacket,siteCharge,charge]
lemma jet_swap12(p q n r s t:Bool):val (jetPacket p q n r s t)=val (jetPacket q p n r s t):=by
 simp only [jetPacket,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
 exact aa_comm p q _
lemma jet_swap23(p q n r s t:Bool):val (jetPacket p q n r s t)=val (jetPacket p n q r s t):=by
 simp only [jetPacket,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
 exact congrArg (fun x=>create (p,Species.a 0)*x) (aa_comm q n _)
lemma jet_locations(p q n r s t:Bool)(H:physical (jetPacket p q n r s t)):
 (p= !s ∧ q= !t ∧ n=r)∨(p= !s ∧ q=r ∧ n= !t)∨
 (p= !t ∧ q= !s ∧ n=r)∨(p= !t ∧ q=r ∧ n= !s)∨
 (p=r ∧ q= !s ∧ n= !t)∨(p=r ∧ q= !t ∧ n= !s):=by
 cases p<;>cases q<;>cases n<;>cases r<;>cases s<;>cases t<;>
  norm_num [physical,jetPacket,siteCharge,charge] at *
lemma jet_normalize(p q n r s t:Bool)(H:physical (jetPacket p q n r s t)):
 val (jetPacket p q n r s t)=jetState r s t:=by
 obtain ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩:=
  jet_locations p q n r s t H
 · rfl
 · rw [jet_swap23];rfl
 · rw [jet_swap12];rfl
 · rw [jet_swap23,jet_swap12];rfl
 · rw [jet_swap12,jet_swap23];rfl
 · rw [jet_swap12,jet_swap23,jet_swap12];rfl
def jetWeight(r s t:Bool)(y:Sites):ℚ:=
 angularRat (leftMoves (jetWord r s t) y) (rightMoves (jetWord r s t) y) (stay (jetWord r s t) y)
lemma jetWeight_eq(r s t:Bool)(y:Sites):(jetWeight r s t y:ℂ)=
 (angularCoeff (leftMoves (jetWord r s t) y) (rightMoves (jetWord r s t) y) (stay (jetWord r s t) y):ℂ):=by
 rw [←angularRat_real];simp [jetWeight]
def jetPicked(r s t R S T:Bool)(y:Sites):ℚ:=
 if physicalBool (reassign (jetWord r s t) y)=true ∧ y[3]?.getD false=R ∧ y[4]?.getD false=S ∧ y[5]?.getD false=T
 then jetWeight r s t y else 0
def jetEntry(r s t R S T:Bool):ℚ:=((choices 6).map (jetPicked r s t R S T)).sum
def jetTerm(r s t:Bool)(y:Sites):Graded:=by
 classical
 exact if physical (reassign (jetWord r s t) y) then (jetWeight r s t y:ℂ) • val (reassign (jetWord r s t) y) else 0
lemma jetTerm_read(r s t:Bool)(y:Sites)(h:y.length=6):
 jetTerm r s t y=
 ∑R:Bool,∑S:Bool,∑T:Bool,(jetPicked r s t R S T y:ℂ) • jetState R S T:=by
 classical
 obtain ⟨p,q,n,R,S,T,rfl⟩:=six_sites y h
 have E:reassign (jetWord r s t) [p,q,n,R,S,T]=jetPacket p q n R S T:=rfl
 unfold jetTerm jetPicked
 rw [E]
 simp only [E,Fintype.sum_bool,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
 by_cases P:physical (jetPacket p q n R S T)
 · rw [if_pos P,jet_normalize _ _ _ _ _ _ P]
   cases R<;>cases S<;>cases T<;>simp [P,(physicalBool_true _).2 P]
 · simp [P,show physicalBool (jetPacket p q n R S T)≠true from fun h=>P ((physicalBool_true _).1 h)]
lemma jetSumRat(l:List Sites)(r s t R S T:Bool):
 ((l.map (jetPicked r s t R S T)).sum:ℂ)=(l.map fun y=>(jetPicked r s t R S T y:ℂ)).sum:=by
 induction l with
 | nil=>simp
 | cons y l ih=>simp [ih]
theorem original_jet(r s t:Bool):
 action (jetWord r s t)=∑R:Bool,∑S:Bool,∑T:Bool,(jetEntry r s t R S T:ℂ) • jetState R S T:=by
 classical
 unfold action
 rw [show (jetWord r s t).length=6 from rfl]
 have J:(choices 6).map (fun y=>if physical (reassign (jetWord r s t) y) then
       algebraMap ℂ Graded (angularCoeff (leftMoves (jetWord r s t) y) (rightMoves (jetWord r s t) y) (stay (jetWord r s t) y):ℂ)*
        val (reassign (jetWord r s t) y) else 0)=(choices 6).map (jetTerm r s t):=by
   apply List.map_congr_left;intro y hy
   simp [jetTerm,jetWeight_eq,Algebra.smul_def]
 rw [J]
 rw [show (choices 6).map (jetTerm r s t)=(choices 6).map (fun y=>
   ∑R:Bool,∑S:Bool,∑T:Bool,(jetPicked r s t R S T y:ℂ) • jetState R S T) by
     apply List.map_congr_left;intro y hy;exact jetTerm_read r s t y (size_choice _ _ hy)]
 simp only [Fintype.sum_bool,List.sum_map_add,sum_smul_const,←jetSumRat,jetEntry]
def jetIndex(r s t:Bool):Fin 8:=⟨(if r then 4 else 0)+(if s then 2 else 0)+(if t then 1 else 0),by cases r<;>cases s<;>cases t<;>decide⟩
def jetTable:Fin 8→Fin 8→ℚ:=
 ![![5/2,1/2,1/2,-1/6,-1/3,0,0,0],
   ![1/2,5/2,0,1/3,1/6,-1/2,0,0],
   ![1/2,0,5/2,1/3,1/6,0,-1/2,0],
   ![-1/2,1,1,11/6,-1/3,1/2,1/2,-1],
   ![-1,1/2,1/2,-1/3,11/6,1,1,-1/2],
   ![0,-1/2,0,1/6,1/3,5/2,0,1/2],
   ![0,0,-1/2,1/6,1/3,0,5/2,1/2],
   ![0,0,0,-1/3,-1/6,1/2,1/2,5/2]]
theorem measured_jet(r s t R S T:Bool):
 jetEntry r s t R S T=jetTable (jetIndex r s t) (jetIndex R S T):=by
 cases r<;>cases s<;>cases t<;>cases R<;>cases S<;>cases T<;>decide +kernel
theorem actual_jet_read(r s t:Bool):
 action (jetWord r s t)=∑R:Bool,∑S:Bool,∑T:Bool,
    (jetTable (jetIndex r s t) (jetIndex R S T):ℂ) • jetState R S T:=by
 rw [original_jet];simp_rw [measured_jet]
#print axioms original_jet
#print axioms actual_jet_read
end AdS5CFT4.SUSY.GaugeScalarMixed
