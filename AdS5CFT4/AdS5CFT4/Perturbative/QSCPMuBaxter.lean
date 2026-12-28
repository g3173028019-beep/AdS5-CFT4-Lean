import AdS5CFT4.Perturbative.QSCPMuPointwise
/-! # Weak-coupling Pμ finite-difference elimination
The physical leading hierarchy P1=0 and polynomiality of μ (under
the QSC weak-coupling analyticity assumptions) are inputs. This proves
the actual reducible μ1,μ2 pair implies the Baxter equation and gives
the converse reconstruction away from zeros of P2. It is valid for
arbitrary complex values, not a chosen numerical spin sample. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC
open Complex

def pairStep(p q a b:ℂ): ℂ × ℂ :=((1-p*q)*a+p^2*b,-q^2*a+(1+p*q)*b)
theorem actual_reduced_rows(m:Mu)(p:Vec)(Z:p 0=0):
    ((shift m p).a,(shift m p).b)=pairStep (p 1) (p 2) m.a m.b:=by
  simp [shift,pairStep,Z]

def pairTransfer(p q p' q':ℂ) : ℂ :=q/p-q'/p'+1/p^2+1/p'^2
theorem eliminate_two_steps {p q p' q' a b a1 b1 a2:ℂ} (P:p≠0)(PP:p'≠0)
    (A:a1=(1-p*q)*a+p^2*b)(B:b1= -q^2*a+(1+p*q)*b)
    (C:a2=(1-p'*q')*a1+p'^2*b1):
    a/p^2+a2/p'^2=pairTransfer p q p' q'*a1:=by
  unfold pairTransfer
  field_simp [P,PP]
  linear_combination p^2*C+p^2*p'^2*B-p'^2*(1+p*q)*A

def rebuild(p q a a1:ℂ) : ℂ :=(a1-(1-p*q)*a)/p^2
theorem rebuild_first {p q a a1:ℂ}(P:p≠0):
    a1=(1-p*q)*a+p^2*rebuild p q a a1:=by
  unfold rebuild
  field_simp [P] <;>ring
theorem rebuild_second {p q p' q' a a1 a2:ℂ} (P:p≠0)(PP:p'≠0)
    (B:a/p^2+a2/p'^2=pairTransfer p q p' q'*a1):
    rebuild p' q' a1 a2= -q^2*a+(1+p*q)*rebuild p q a a1:=by
  unfold rebuild pairTransfer at *
  field_simp [P,PP] at B ⊢
  linear_combination B

def forward (f: ℂ → ℂ)(u:ℂ) : ℂ :=f (u+I)
def plus (f: ℂ → ℂ)(u:ℂ) : ℂ :=f (u+I/2)
def minus (f: ℂ → ℂ)(u:ℂ) : ℂ :=f (u-I/2)
def transfer(p q: ℂ → ℂ)(u:ℂ) : ℂ :=pairTransfer (minus p u) (minus q u) (plus p u) (plus q u)
def Baxter(p q Q: ℂ → ℂ)(u:ℂ) : ℂ :=
    Q (u-I)/(minus p u)^2+Q (u+I)/(plus p u)^2-transfer p q u*Q u

-- Use μ1(u)=Q(u−i/2), so the actual pair is centered at u.
theorem physical_elimination (p q a b: ℂ → ℂ){u:ℂ}
    (P:minus p u≠0)(PP:plus p u≠0)
    (H:(a (u+I/2),b (u+I/2))=pairStep (minus p u) (minus q u) (a (u-I/2)) (b (u-I/2)))
    (J:a (u+I/2+I)=(1-plus p u*plus q u)*a (u+I/2)+(plus p u)^2*b (u+I/2)):
    Baxter p q (plus a) u=0:=by
  have U:=eliminate_two_steps P PP (congrArg Prod.fst H) (congrArg Prod.snd H) J
  unfold Baxter transfer plus
  rw [show u-I+I/2=u-I/2 by ring,show u+I+I/2=u+I/2+I by ring]
  exact sub_eq_zero.mpr U

end AdS5CFT4.Perturbative.QSC
#print axioms AdS5CFT4.Perturbative.QSC.physical_elimination
#print axioms AdS5CFT4.Perturbative.QSC.rebuild_second
