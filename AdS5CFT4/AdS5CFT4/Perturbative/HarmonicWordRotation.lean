import AdS5CFT4.Perturbative.HarmonicAngular
import AdS5CFT4.SUSY.Ward
import Mathlib.Algebra.MvPolynomial.Basic
/-! # Reconstructed full singleton oscillator rotation on actual graded words.
Two bosonic Weyl letter species (a,b) and the four fermions c remain
independent. Bosonic factors live in a commuting coordinate algebra and
fermionic factors in one exterior algebra over both sites; consequently
Pauli exclusion and inter-site minus signs are actual algebraic identities.
Use the standard N=4 oscillator cut after MHV phase-space reduction as an
explicit physical one-loop input, not a derivation of the scattering theory. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HarmonicCut
open Matrix Complex
open scoped BigOperators
inductive Species
  | a : Fin 2→Species
  | b : Fin 2→Species
  | c : Fin 4→Species
  deriving DecidableEq
abbrev Leg:=Bool×Species
abbrev Bos:=MvPolynomial (Bool×Bool×Fin 2) ℂ
abbrev FerVec:=(Bool×Fin 4)→Bos
abbrev Graded:=ExteriorAlgebra Bos FerVec
def singleF (p:Bool) (a:Fin 4):FerVec:=fun k=>if k=(p,a) then 1 else 0
def create (x:Leg):Graded:=match x.2 with
  | .a k=>algebraMap Bos Graded (MvPolynomial.X (x.1,false,k))
  | .b k=>algebraMap Bos Graded (MvPolynomial.X (x.1,true,k))
  | .c k=>ExteriorAlgebra.ι Bos (singleF x.1 k)
def val (w:List Leg):Graded:=(w.map create).prod
theorem repeated (s:Bool) (f:Fin 4):val [(s,Species.c f),(s,Species.c f)]=0:=by
  simp [val,create,ExteriorAlgebra.ι_sq_zero]
theorem fermion_swap (s t:Bool) (a b:Fin 4):
    val [(s,Species.c a),(t,Species.c b)]+val [(t,Species.c b),(s,Species.c a)]=0:=by
  simp only [val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,create]
  exact ExteriorAlgebra.ι_add_mul_swap _ _
def weight (θ:ℝ) (p q:Bool):ℂ:=if p=q then Real.cos θ else if p then -(Real.sin θ:ℂ) else Real.sin θ
def localRot (θ:ℝ) (x:Leg):Graded:=
    algebraMap ℂ Graded (weight θ x.1 false)*create (false,x.2)+
    algebraMap ℂ Graded (weight θ x.1 true)*create (true,x.2)
def rotateWord (θ:ℝ) (w:List Leg):Graded:=(w.map (localRot θ)).prod
abbrev Sites:=List Bool
def reassign (w:List Leg) (y:Sites):List Leg:=List.zipWith (fun x q=>(q,x.2)) w y
def coef (θ:ℝ) (w:List Leg) (y:Sites):ℂ:=(List.zipWith (fun x q=>weight θ x.1 q) w y).prod
def choices : ℕ→List Sites
  | 0=>[[]]
  | n+1=>(choices n).map (false::·)++(choices n).map (true::·)
theorem size_choice (n:ℕ) (y:Sites) (H:y∈choices n):y.length=n:=by
  induction n generalizing y with
  | zero=>simpa [choices] using H
  | succ n I=>
    simp only [choices,List.mem_append,List.mem_map] at H
    rcases H with ⟨a,A,rfl⟩|⟨a,A,rfl⟩ <;>simp [I a A]
theorem actual_rotation (θ:ℝ) (w:List Leg):
    rotateWord θ w=((choices w.length).map (fun y=>algebraMap ℂ Graded (coef θ w y)*val (reassign w y))).sum:=by
  induction w with
  | nil=>simp [rotateWord,choices,coef,val,reassign]
  | cons x w IH=>
    have E (q:Bool) (y:Sites):
        (algebraMap ℂ Graded (weight θ x.1 q)*create (q,x.2))*
          (algebraMap ℂ Graded (coef θ w y)*val (reassign w y))=
        algebraMap ℂ Graded (coef θ (x::w) (q::y))*val (reassign (x::w) (q::y)):=by
      rw [show coef θ (x::w) (q::y)=weight θ x.1 q*coef θ w y from rfl,
        show val (reassign (x::w) (q::y))=create (q,x.2)*val (reassign w y) from rfl,map_mul]
      have C:Commute (algebraMap ℂ Graded (coef θ w y)) (create (q,x.2)):=Algebra.commutes _ _
      simp only [mul_assoc]
      rw [←mul_assoc (create (q,x.2)),←C.eq,mul_assoc]
    change localRot θ x*rotateWord θ w=_
    rw [IH];simp only [List.length_cons,choices,List.map_append,List.sum_append,List.map_map,Function.comp_def,localRot,add_mul,←List.sum_map_mul_left]
    rw [List.sum_map_add]
    congr 1 <;> apply congrArg List.sum <;>apply List.map_congr_left <;>intro y _ <;>apply E
def leftMoves (w:List Leg) (y:Sites):ℕ:=((List.zip w y).filter (fun q=>q.1.1 && !q.2)).length
def rightMoves (w:List Leg) (y:Sites):ℕ:=((List.zip w y).filter (fun q=>!q.1.1 && q.2)).length
def stay (w:List Leg) (y:Sites):ℕ:=((List.zip w y).filter (fun q=>q.1.1==q.2)).length
theorem marked_word (θ:ℝ) (w:List Leg) (y:Sites):
    coef θ w y=(-1:ℂ)^(leftMoves w y)*(Real.sin θ:ℂ)^(leftMoves w y+rightMoves w y)*(Real.cos θ:ℂ)^(stay w y):=by
  induction w generalizing y with
  | nil=>simp [coef,leftMoves,rightMoves,stay]
  | cons x w I=>
    cases y with
    | nil=>simp [coef,leftMoves,rightMoves,stay]
    | cons q y=>
      rcases x with ⟨p,x⟩
      rw [show coef θ ((p,x)::w) (q::y)=weight θ p q*coef θ w y from rfl,I]
      cases p <;>cases q <;>
        simp [weight,leftMoves,rightMoves,stay,List.zip_cons_cons,pow_succ,pow_add] <;>ring
def charge (x:Species):ℤ:=match x with
  | .a _=>1
  | .b _=> -1
  | .c _=>1
def siteCharge (p:Bool) (w:List Leg):ℤ:=((w.filter (fun x=>x.1==p)).map (fun x=>charge x.2)).sum
def physical (w:List Leg):Prop:=siteCharge false w=2 ∧ siteCharge true w=2
def physicalMask (w:List Leg) (y:Sites):Prop:=physical (reassign w y)
theorem boson_commute (s:Bool) (a:Fin 2) (t:Leg):create (s,Species.a a)*create t=create t*create (s,Species.a a):=
  Algebra.commutes _ _
end AdS5CFT4.Perturbative.HarmonicCut
#print axioms AdS5CFT4.Perturbative.HarmonicCut.actual_rotation
#print axioms AdS5CFT4.Perturbative.HarmonicCut.marked_word
