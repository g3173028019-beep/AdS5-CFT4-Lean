import AdS5CFT4.Localization.CurvatureNotebookWeakInputs
/-! True second-order expansions of all nine normalized
ancillary source terms. The actual remainder remains
continuous on the weak-coupling/circle parameter domain. -/
noncomputable section
open Complex Real Set
namespace AdS5CFT4.Localization.CurvatureNotebook
open AdS5CFT4.Localization.CurvatureWeakJet

def ev(φ:ℝ)(P:Poly)(p:Point):ℂ:=eval φ paramP p P

def plusWeak(φ g:ℝ)(p:Point):ℂ:=
  (-2:ℂ)*(ev φ (mul (mul U V) (mul Jx Jy)) p*rY φ g p*rY φ g p*eP φ g p)+
  (-2:ℂ)*(ev φ (mul (mul U V) (mul Jx Jy)) p*rX φ g p*rY φ g p*eP2 φ g p)+
  2*(ev φ (mul (mul U V) Jx) p*rY φ g p*eP φ g p)+
  2*(ev φ (mul (mul U V) Jy) p*rY φ g p*eP φ g p)+
  ev φ (mul (mul U V) Jy) p*rRho φ g p*rY φ g p*rY φ g p*eP φ g p

def minusWeak(φ g:ℝ)(p:Point):ℂ:=
  ev φ (mul (mul U V) Jy) p*rRho φ g p*rX φ g p*rX φ g p*eM φ g p

def zeroWeak(φ g:ℝ)(p:Point):ℂ:=
  2*(ev φ (mul (mul U V) (mul Jx Jy)) p*rX φ g p*rY φ g p)+
  (-2:ℂ)*(ev φ (mul (mul U V) Jy) p*rRho φ g p*rX φ g p*rY φ g p)+
  (-4:ℂ)*(ev φ (mul X (mul V Jy)) p*rY φ g p)

def sourceBoth(φ:ℝ):EvalExpansion radiusB (fun _ p=>ev φ (mul (mul U V) (mul Jx Jy)) p) φ paramP both:=
  evalConst radiusB φ paramP _
def sourceLeft(φ:ℝ):EvalExpansion radiusB (fun _ p=>ev φ (mul (mul U V) Jx) p) φ paramP left:=
  evalConst radiusB φ paramP _
def sourceRight(φ:ℝ):EvalExpansion radiusB (fun _ p=>ev φ (mul (mul U V) Jy) p) φ paramP right:=
  evalConst radiusB φ paramP _
def sourceE1(φ:ℝ):EvalExpansion radiusB (eP φ) φ paramP ep:=exExpansion φ _
def sourceE2(φ:ℝ):EvalExpansion radiusB (eP2 φ) φ paramP ep2:=exExpansion φ _
def sourceEm(φ:ℝ):EvalExpansion radiusB (eM φ) φ paramP em:=exExpansion φ _

def plusExpansion(φ:ℝ)(H:|φ|<π):EvalExpansion radiusB (plusWeak φ) φ paramP plus:=
  evalAdd (evalAdd (evalAdd (evalAdd
    (evalScale (evalMul (evalMul (evalMul (sourceBoth φ) (ryExpansion φ H)) (ryExpansion φ H)) (sourceE1 φ)) (-2))
    (evalScale (evalMul (evalMul (evalMul (sourceBoth φ) (rxExpansion φ H)) (ryExpansion φ H)) (sourceE2 φ)) (-2)))
    (evalScale (evalMul (evalMul (sourceLeft φ) (ryExpansion φ H)) (sourceE1 φ)) 2))
    (evalScale (evalMul (evalMul (sourceRight φ) (ryExpansion φ H)) (sourceE1 φ)) 2))
    (evalMul (evalMul (evalMul (evalMul (sourceRight φ) (rhoExpansion φ H)) (ryExpansion φ H)) (ryExpansion φ H)) (sourceE1 φ))

def minusExpansion(φ:ℝ)(H:|φ|<π):EvalExpansion radiusB (minusWeak φ) φ paramP minus:=
  evalMul (evalMul (evalMul (evalMul (sourceRight φ) (rhoExpansion φ H)) (rxExpansion φ H)) (rxExpansion φ H)) (sourceEm φ)

def zeroExpansion(φ:ℝ)(H:|φ|<π):EvalExpansion radiusB (zeroWeak φ) φ paramP zero:=
  evalAdd (evalAdd
    (evalScale (evalMul (evalMul (sourceBoth φ) (rxExpansion φ H)) (ryExpansion φ H)) 2)
    (evalScale (evalMul (evalMul (evalMul (sourceRight φ) (rhoExpansion φ H)) (rxExpansion φ H)) (ryExpansion φ H)) (-2)))
    (evalScale (evalMul (evalConst radiusB φ paramP (mul X (mul V Jy))) (ryExpansion φ H)) (-4))

#print axioms plusExpansion
#print axioms zeroExpansion
end AdS5CFT4.Localization.CurvatureNotebook
