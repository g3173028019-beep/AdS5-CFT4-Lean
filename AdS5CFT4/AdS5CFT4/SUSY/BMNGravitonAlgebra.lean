import AdS5CFT4.SUSY.BMNCohomologyWordRead
/-! A larger actual color-letter algebra containing all quadratic BMN
graviton representatives: after setting f=0 only even length words
remain. We use the genuine exterior product and f convolution. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.BMNCohomology

def markedWord (m:Exp) (b o:List Slot):A:=
  Finsupp.single m (phiWord b • psiWord o)

lemma markedWord_read(m:Exp)(b o:List Slot):
    markedWord m b o=Finsupp.single m (wordRep ⟨1,b,o⟩):=by
  simp [markedWord,wordRep]

lemma phiWord_append (b d:List Slot):
    phiWord (b++d)=phiWord b*phiWord d:=by
  induction b with
  | nil=>simp [phiWord]
  | cons a b ih=>simp [phiWord,ih,mul_assoc]

lemma psiWord_append (o p:List Slot):
    psiWord (o++p)=psiWord o*psiWord p:=by
  induction o with
  | nil=>simp [psiWord]
  | cons a o ih=>simp [psiWord,ih,mul_assoc]

theorem markedWord_mul (m n:Exp) (b o d p:List Slot):
    prod (markedWord m b o) (markedWord n d p)=
       markedWord (m+n) (b++d) (o++p):=by
  rw [markedWord,markedWord,prod_single,markedWord,phiWord_append,psiWord_append,
    smul_mul_assoc,mul_smul_comm,smul_smul]

/-- Complex-linear span of words that are even at f=0. We permit
arbitrary f-dependent words, making the eventual obstruction stronger
than merely excluding the usual quadratic graviton algebra. -/
inductive EvenZeroF : A→Prop
 | zero : EvenZeroF 0
 | word (m:Exp) (b o:List Slot) (h:m=0→Even (b.length+o.length)) :
     EvenZeroF (markedWord m b o)
 | add {a b:A}:EvenZeroF a→EvenZeroF b→EvenZeroF (a+b)
 | smul (c:ℂ) {a:A}:EvenZeroF a→EvenZeroF ((MvPolynomial.C c:R) • a)

theorem evenZeroF_mul {a b:A} (ha:EvenZeroF a) (hb:EvenZeroF b):
    EvenZeroF (prod a b):=by
  induction ha with
  | zero=>rw [prod_zero_left]; exact .zero
  | add _ _ ia ib=>rw [prod_add_left]; exact .add ia ib
  | smul c _ ih=>rw [prod_smul_left]; exact .smul c ih
  | word m w o hm=>
    induction hb with
    | zero=>rw [prod_zero_right]; exact .zero
    | add _ _ ia ib=>rw [prod_add_right]; exact .add ia ib
    | smul c _ ih=>rw [prod_smul_right]; exact .smul c ih
    | word n v p hn=>
      rw [markedWord_mul]
      apply EvenZeroF.word
      intro h
      have hmn:m=0∧n=0:=by
        constructor
        · ext i; have hi:=congrArg (fun e:Exp=>e i) h
          simp only [Finsupp.add_apply,Finsupp.zero_apply] at hi
          simp only [Finsupp.zero_apply]
          omega
        · ext i; have hi:=congrArg (fun e:Exp=>e i) h
          simp only [Finsupp.add_apply,Finsupp.zero_apply] at hi
          simp only [Finsupp.zero_apply]
          omega
      simp only [List.length_append]
      rw [show w.length+v.length+(o.length+p.length)=
         (w.length+o.length)+(v.length+p.length) by omega]
      exact (hm hmn.1).add (hn hmn.2)

theorem actual_quadratic_word (m:Exp) (b o:List Slot)
    (h:(∑j:I,m j)+b.length+o.length=2):
    EvenZeroF (markedWord m b o):=by
  apply EvenZeroF.word
  intro hm
  subst m
  simp at h
  rw [h]
  decide

#print axioms markedWord_mul
#print axioms evenZeroF_mul
#print axioms actual_quadratic_word
end AdS5CFT4.SUSY.BMNCohomology
