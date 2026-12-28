import AdS5CFT4.Perturbative.TraceProduct
import AdS5CFT4.Perturbative.TraceCutCertificate

/-! # Exact cross-trace joining from the normal-ordered matrix vertex

The rooted cuts of two scalar words are literal derivatives.
Every oriented join retains its own multiplicity. This general
identity is used to independently compute the missing double-trace
column of the first unprotected planar parity pair (L=7).
-/
namespace AdS5CFT4.SUSY.SevenParity
open AdS5CFT4.Perturbative Matrix TraceCut
open scoped BigOperators
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
noncomputable section

def roots (f:Bool) (w:Word) : List Word :=
  (cuts f w).map fun c=>c.2++c.1

lemma roots_grad (f:Bool) (w:Word) :
    grad f (obs w:Pol ι R) = ((roots f w).map word).sum := by
  rw [grad_obs];simp [roots,Function.comp_def]

lemma two_list_read (p q:List Word) :
    (comm (letter false) (letter true)*
      ((p.map word).sum*(q.map word).sum) : Matrix ι ι (Pol ι R)).trace =
      (p.map fun a=>(q.map fun b=>outSign (a++b)).sum).sum := by
  induction p with
  | nil=>simp
  | cons a p ih=>
    simp only [List.map_cons,List.sum_cons,add_mul,mul_add,trace_add,ih]
    congr 1
    rw [←Matrix.mul_assoc]
    rw [tr_left_list]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    rw [Matrix.mul_assoc,←word_append,tr_comm_word]

def crossPos (u v:Word) : List Word :=
  (roots false u).flatMap (fun a=>(roots true v).flatMap fun b=>
    [true::false::a++b,false::true::b++a]) ++
  (roots false v).flatMap (fun a=>(roots true u).flatMap fun b=>
    [true::false::a++b,false::true::b++a])

def crossNeg (u v:Word) : List Word :=
  (roots false u).flatMap (fun a=>(roots true v).flatMap fun b=>
    [false::true::a++b,true::false::b++a]) ++
  (roots false v).flatMap (fun a=>(roots true u).flatMap fun b=>
    [false::true::a++b,true::false::b++a])

lemma sum_map_add {α T:Type*}[AddCommMonoid T](l:List α)(f g:α→T):
    (l.map (fun a=>f a+g a)).sum=(l.map f).sum+(l.map g).sum:=by
  induction l with
  | nil=>simp
  | cons a l ih=>simp only [List.map_cons,List.sum_cons,ih];ac_rfl

lemma flat_pair_read (p q:List Word) :
    (((p.flatMap fun a=>q.flatMap fun b=>[true::false::a++b,false::true::b++a]).map obs).sum :
      Pol ι R) -
    ((p.flatMap fun a=>q.flatMap fun b=>[false::true::a++b,true::false::b++a]).map obs).sum =
    -((p.map fun a=>(q.map fun b=>outSign (a++b)).sum).sum) +
      (q.map fun b=>(p.map fun a=>outSign (b++a)).sum).sum := by
  have swap (p q:List Word) :
      ((p.map fun a=>(q.map fun b=>outSign (b++a)).sum).sum : Pol ι R) =
        (q.map fun b=>(p.map fun a=>outSign (b++a)).sum).sum := by
    induction p with
    | nil=>simp
    | cons a p ih=>
      simp only [List.map_cons,List.sum_cons,ih]
      rw [sum_map_add]
  rw [←swap p q]
  induction p with
  | nil=>simp
  | cons a p ih=>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    have H : (((q.flatMap fun b=>[true::false::a++b,false::true::b++a]).map obs).sum :
        Pol ι R)-((q.flatMap fun b=>[false::true::a++b,true::false::b++a]).map obs).sum =
      -((q.map fun b=>outSign (a++b)).sum)+(q.map fun b=>outSign (b++a)).sum := by
      clear ih
      induction q with
      | nil=>simp
      | cons b q hq=>
        simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,
          List.sum_cons,List.map_nil,List.sum_nil,add_zero,outSign,List.cons_append] at hq ⊢
        linear_combination hq
    linear_combination H+ih

theorem actual_join (u v:Word) :
    oneLoop (obs u*obs v:Pol ι R)=obs v*oneLoop (obs u)+obs u*oneLoop (obs v)+
      ((crossPos u v).map obs).sum-((crossNeg u v).map obs).sum := by
  rw [oneLoop_product]
  simp only [roots_grad,mul_add,Matrix.trace_add]
  have G(p q:List Word) :
      (Perturbative.comm (letter false) (letter true)*
        Perturbative.comm ((p.map word).sum) ((q.map word).sum):
          Matrix ι ι (Pol ι R)).trace =
        (p.map fun a=>(q.map fun b=>outSign (a++b)).sum).sum-
          (q.map fun b=>(p.map fun a=>outSign (b++a)).sum).sum := by
    change (Perturbative.comm (letter false) (letter true)*
      ((p.map word).sum*(q.map word).sum-(q.map word).sum*(p.map word).sum):
        Matrix ι ι (Pol ι R)).trace = _
    rw [mul_sub,Matrix.trace_sub,two_list_read,two_list_read]
  rw [G,G]
  simp only [crossPos,crossNeg,List.map_append,List.sum_append]
  have H1:=flat_pair_read (ι:=ι) (R:=R) (roots false u) (roots true v)
  have H2:=flat_pair_read (ι:=ι) (R:=R) (roots false v) (roots true u)
  linear_combination -H1-H2

#print axioms actual_join
end
end AdS5CFT4.SUSY.SevenParity
