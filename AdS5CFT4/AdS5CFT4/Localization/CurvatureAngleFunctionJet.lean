import AdS5CFT4.Localization.CurvatureJetReciprocal
/-! Small typed algebra of actual continuous two-circle jets.
Joint g-continuity is preserved by the literal coefficient
operations. The half-period parity is preserved as well,
which will control the physical vanishing first angular term. -/
noncomputable section
open Complex Real Set
namespace AdS5CFT4.Localization.CurvatureWeakJet

structure FuncJet where
  a:Point→ℂ
  b:Point→ℂ
  c:Point→ℂ
def fjConst(a:Point→ℂ):FuncJet:=⟨a,fun _=>0,fun _=>0⟩
def fjAdd(J K:FuncJet):FuncJet:=⟨fun p=>J.a p+K.a p,fun p=>J.b p+K.b p,fun p=>J.c p+K.c p⟩
def fjMul(J K:FuncJet):FuncJet:=⟨fun p=>J.a p*K.a p,fun p=>J.a p*K.b p+J.b p*K.a p,
  fun p=>J.a p*K.c p+J.b p*K.b p+J.c p*K.a p⟩
def fjScale(q:ℂ)(J:FuncJet):FuncJet:=⟨fun p=>q*J.a p,fun p=>q*J.b p,fun p=>q*J.c p⟩
instance:Mul FuncJet:=⟨fjMul⟩
instance:Add FuncJet:=⟨fjAdd⟩
abbrev FuncExpansion(r:ℝ)(f:ℝ→Point→ℂ)(J:FuncJet):Type:=Expansion r f J.a J.b J.c

def fjConstE(r:ℝ)(a:Point→ℂ)(A:Continuous a):
    FuncExpansion r (fun _ p=>a p) (fjConst a):=expansion_const r a A
def fjAddE{r:ℝ}{f k:ℝ→Point→ℂ}{J K:FuncJet}
    (F:FuncExpansion r f J)(H:FuncExpansion r k K):
    FuncExpansion r (fun g p=>f g p+k g p) (J+K):=addExpansion F H
def fjMulE{r:ℝ}{f k:ℝ→Point→ℂ}{J K:FuncJet}
    (F:FuncExpansion r f J)(H:FuncExpansion r k K):
    FuncExpansion r (fun g p=>f g p*k g p) (J*K):=mulExpansion F H
def fjScaleE{r:ℝ}{f:ℝ→Point→ℂ}{J:FuncJet}
    (F:FuncExpansion r f J)(q:ℂ):
    FuncExpansion r (fun g p=>q*f g p) (fjScale q J):=scaleExpansion F q

structure JointContinuous(J:ℝ→FuncJet):Prop where
  a:Continuous (fun q:ℝ×Point=>(J q.1).a q.2)
  b:Continuous (fun q:ℝ×Point=>(J q.1).b q.2)
  c:Continuous (fun q:ℝ×Point=>(J q.1).c q.2)

lemma fj_const_cont(a:Point→ℂ)(A:Continuous a):JointContinuous (fun _=>fjConst a):=
  ⟨A.comp continuous_snd,continuous_const,continuous_const⟩
lemma fj_add_cont {J K:ℝ→FuncJet}(A:JointContinuous J)(B:JointContinuous K):
    JointContinuous (fun g=>J g+K g):=⟨A.a.add B.a,A.b.add B.b,A.c.add B.c⟩
lemma fj_mul_cont {J K:ℝ→FuncJet}(A:JointContinuous J)(B:JointContinuous K):
    JointContinuous (fun g=>J g*K g):=
  ⟨A.a.mul B.a,(A.a.mul B.b).add (A.b.mul B.a),
    ((A.a.mul B.c).add (A.b.mul B.b)).add (A.c.mul B.a)⟩
lemma fj_scale_cont {J:ℝ→FuncJet}(A:JointContinuous J)(q:ℂ):
    JointContinuous (fun g=>fjScale q (J g)):=
  ⟨A.a.const_mul _,A.b.const_mul _,A.c.const_mul _⟩

def halfShift(p:Point):Point:=(p.1+1/2,p.2+1/2)
structure JetParity(J:FuncJet)(ε:ℂ):Prop where
  a:∀p,J.a (halfShift p)=ε*J.a p
  b:∀p,J.b (halfShift p)= -ε*J.b p
  c:∀p,J.c (halfShift p)=ε*J.c p

lemma fj_const_parity(a:Point→ℂ)(ε:ℂ)(A:∀p,a (halfShift p)=ε*a p):JetParity (fjConst a) ε:=
  ⟨A,fun p=>by simp [fjConst],fun p=>by simp [fjConst]⟩
lemma fj_add_parity {J K:FuncJet}{ε:ℂ}(A:JetParity J ε)(B:JetParity K ε):
    JetParity (J+K) ε:=by
  constructor <;> intro p
  · change J.a (halfShift p)+K.a (halfShift p)=_
    rw [A.a,B.a];change _=ε*(J.a p+K.a p);ring
  · change J.b (halfShift p)+K.b (halfShift p)=_
    rw [A.b,B.b];change _= -ε*(J.b p+K.b p);ring
  · change J.c (halfShift p)+K.c (halfShift p)=_
    rw [A.c,B.c];change _=ε*(J.c p+K.c p);ring
lemma fj_mul_parity {J K:FuncJet}{ε δ:ℂ}(A:JetParity J ε)(B:JetParity K δ):
    JetParity (J*K) (ε*δ):=by
  constructor <;> intro p
  · change J.a (halfShift p)*K.a (halfShift p)=(ε*δ)*(J.a p*K.a p)
    rw [A.a,B.a];ring
  · change J.a (halfShift p)*K.b (halfShift p)+J.b (halfShift p)*K.a (halfShift p)
      = -(ε*δ)*(J.a p*K.b p+J.b p*K.a p)
    rw [A.a,A.b,B.a,B.b];ring
  · change J.a (halfShift p)*K.c (halfShift p)+J.b (halfShift p)*K.b (halfShift p)+
      J.c (halfShift p)*K.a (halfShift p)=(ε*δ)*(J.a p*K.c p+J.b p*K.b p+J.c p*K.a p)
    rw [A.a,A.b,A.c,B.a,B.b,B.c];ring
lemma fj_scale_parity {J:FuncJet}{ε:ℂ}(A:JetParity J ε)(q:ℂ):JetParity (fjScale q J) ε:=by
  constructor <;> intro p <;> unfold fjScale <;> dsimp only
  · rw [A.a];ring
  · rw [A.b];ring
  · rw [A.c];ring

def expFJ(v:Point→ℂ):FuncJet:=⟨fun _=>1,v,fun p=>v p^2/2⟩
lemma expFJ_parity(v:Point→ℂ)(P:∀p,v (halfShift p)= -v p):JetParity (expFJ v) 1:=by
  constructor
  · intro p;simp [expFJ]
  · intro p;simp [expFJ,P]
  · intro p;simp [expFJ,P]

#print axioms fj_mul_parity
end AdS5CFT4.Localization.CurvatureWeakJet
