import AdS5CFT4.Gauge.STULongStaticMetric
/-! Physical static-chart radial metric jets. The perturbation
(δg_{tt}=-A u,δg_{tz}=v,δg_{zz}=C w) is a genuine field, so its
coordinate Hessian includes product derivatives of A,C. Merely
differentiating the perturbation ratios would give wrong equations. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Finset
open scoped BigOperators
def er(a:N):ℝ:=if a=1 then 1 else 0
def diag3(A D C:ℝ)(a b:N):ℝ:=if a=0 ∧ b=0 then -A
  else if a=1 ∧ b=1 then D else if a=2 ∧ b=2 then C else 0
def pert3(T V0 W:ℝ)(a b:N):ℝ:=if a=0 ∧ b=0 then T
  else if a=2 ∧ b=2 then W else if (a=0 ∧ b=2)∨(a=2 ∧ b=0) then V0 else 0
structure BgJet where
  A1 : ℝ
  D1 : ℝ
  C1 : ℝ
  A2 : ℝ
  D2 : ℝ
  C2 : ℝ
structure PertJet where
  T1 : V
  V1 : V
  W1 : V
  T2 : Mat
  V2 : Mat
  W2 : Mat
  symT : ∀a b,T2 a b=T2 b a
  symV : ∀a b,V2 a b=V2 b a
  symW : ∀a b,W2 a b=W2 b a
def bgFirst(B:BgJet)(a i j:N):ℝ:=er a*diag3 B.A1 B.D1 B.C1 i j
def bgSecond(B:BgJet)(a b i j:N):ℝ:=er a*er b*diag3 B.A2 B.D2 B.C2 i j
def pertFirst(M:Base)(P:Pert)(B:BgJet)(J:PertJet)(a i j:N):ℝ:=
  pert3 (-er a*B.A1*P.tt-M.A*J.T1 a) (J.V1 a)
    (er a*B.C1*P.zz+M.C*J.W1 a) i j
def pertSecond(M:Base)(P:Pert)(B:BgJet)(J:PertJet)(a b i j:N):ℝ:=
  pert3 (-er a*er b*B.A2*P.tt-er a*B.A1*J.T1 b-er b*B.A1*J.T1 a-M.A*J.T2 a b)
    (J.V2 a b)
    (er a*er b*B.C2*P.zz+er a*B.C1*J.W1 b+er b*B.C1*J.W1 a+M.C*J.W2 a b) i j
def locRic(M:Base)(P:Pert)(B:BgJet)(J:PertJet)(a c:N):ℝ:=
  coordLinRic (staticJ M) (staticInvVar M P) (bgFirst B) (pertFirst M P B J)
    (bgSecond B) (pertSecond M P B J) a c
-- Ordinary product first and second jets tested on actual coordinate
-- line functions. Along a coordinate axis its radial coefficient
-- varies iff a=1; for a mixed derivative the second instance retains
-- the derivative of the first coefficient.
theorem product_first{A u:ℝ→ℝ}{r a b:ℝ}
    (H:HasDerivAt A a r)(K:HasDerivAt u b r):
    HasDerivAt (fun s=>A s*u s) (a*u r+A r*b) r:=H.mul K
theorem product_second{A A1 u ua:ℝ→ℝ}{r a a1 b b1:ℝ}
    (H:HasDerivAt A a r)(H1:HasDerivAt A1 a1 r)
    (K:HasDerivAt u b r)(K1:HasDerivAt ua b1 r):
    HasDerivAt (fun s=>A1 s*u s+A s*ua s)
      (a1*u r+A1 r*b+a*ua r+A r*b1) r:=by
  convert (H1.mul K).add (H.mul K1) using 1 <;>ring
theorem actual_rϵ_jet(M:Base)(P:Pert)(B:BgJet)(J:PertJet)
    (Q:Background)(V0:LinearPert)(i j:N):
    HasDerivAt (fun ε=>exactStaticResidual M P Q V0 (bgFirst B) (pertFirst M P B J)
      (bgSecond B) (pertSecond M P B J) ε i j)
        (locRic M P B J i j-coordδStress Q V0 (staticG M) i j) 0:=
  exact_static_Einstein_jet M P Q V0 (bgFirst B) (pertFirst M P B J)
    (bgSecond B) (pertSecond M P B J) i j
#print axioms product_second
#print axioms actual_rϵ_jet
end AdS5CFT4.Gauge.STULongDual
