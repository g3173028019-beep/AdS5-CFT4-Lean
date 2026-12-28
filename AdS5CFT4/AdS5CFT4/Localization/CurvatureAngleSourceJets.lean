import AdS5CFT4.Localization.CurvatureAngleFunctionJet
import AdS5CFT4.Localization.CurvatureNotebookAngleRatios
import AdS5CFT4.Localization.CurvatureAngleKernelJet
/-! Actual h=gφ second jets of the original unabsorbed source
at arbitrary positive g. Unlike the earlier small-g jet,
the Bessel coefficients are the full measured projections.
All nine structures and three finite-part kernels appear. -/
noncomputable section
open Complex Real Set
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CurvatureWeakJet
open AdS5CFT4.Localization.CurvatureContour (z w jac z_cont w_cont jac_cont)
open AdS5CFT4.Localization.CurvatureTiltKernel (hKernel hKernelExpansion regularK regularK_cont)

def angU(p:Point):ℂ:=w p.1
def angV(p:Point):ℂ:=w p.2
def angJx(p:Point):ℂ:=jac p.1
def angJy(p:Point):ℂ:=jac p.2
def angX(p:Point):ℂ:=z p.1
def angBoth(p:Point):ℂ:=angU p*angV p*angJx p*angJy p
def angLeft(p:Point):ℂ:=angU p*angV p*angJx p
def angRight(p:Point):ℂ:=angU p*angV p*angJy p
def angXRight(p:Point):ℂ:=angX p*angV p*angJy p
def angL1(p:Point):ℂ:=2*(angJy p-angJx p)
def angL2(p:Point):ℂ:=2*(angJy p+angJx p)
def angLm(p:Point):ℂ:=2*(angJx p-angJy p)
def angE1(h:ℝ)(p:Point):ℂ:=Complex.exp ((h:ℂ)*angL1 p)
def angE2(h:ℝ)(p:Point):ℂ:=Complex.exp ((h:ℂ)*angL2 p)
def angEm(h:ℝ)(p:Point):ℂ:=Complex.exp ((h:ℂ)*angLm p)
def angRX(g h:ℝ)(p:Point):ℂ:=angleR g h p
def angRY(g h:ℝ)(p:Point):ℂ:=angleR g h (swapped p)
def angRho(g h:ℝ)(p:Point):ℂ:=angleRho g h p

lemma angU_cont:Continuous angU:=w_cont.comp continuous_fst
lemma angV_cont:Continuous angV:=w_cont.comp continuous_snd
lemma angJx_cont:Continuous angJx:=jac_cont.comp continuous_fst
lemma angJy_cont:Continuous angJy:=jac_cont.comp continuous_snd
lemma angX_cont:Continuous angX:=z_cont.comp continuous_fst
lemma angBoth_cont:Continuous angBoth:=((angU_cont.mul angV_cont).mul angJx_cont).mul angJy_cont
lemma angLeft_cont:Continuous angLeft:=(angU_cont.mul angV_cont).mul angJx_cont
lemma angRight_cont:Continuous angRight:=(angU_cont.mul angV_cont).mul angJy_cont
lemma angXRight_cont:Continuous angXRight:=(angX_cont.mul angV_cont).mul angJy_cont
lemma angL1_cont:Continuous angL1:=(angJy_cont.sub angJx_cont).const_mul _
lemma angL2_cont:Continuous angL2:=(angJy_cont.add angJx_cont).const_mul _
lemma angLm_cont:Continuous angLm:=(angJx_cont.sub angJy_cont).const_mul _

def jRX(g:ℝ):FuncJet:=⟨nq0 g qS,nq1 g qS,nq2 g qS⟩
def jRY(g:ℝ):FuncJet:=⟨nq0 g qS∘swapped,nq1 g qS∘swapped,nq2 g qS∘swapped⟩
def jRho(g:ℝ):FuncJet:=⟨nq0 g qB,nq1 g qB,nq2 g qB⟩
def jBoth:FuncJet:=fjConst angBoth
def jLeft:FuncJet:=fjConst angLeft
def jRight:FuncJet:=fjConst angRight
def jXRight:FuncJet:=fjConst angXRight
def jE1:FuncJet:=expFJ angL1
def jE2:FuncJet:=expFJ angL2
def jEm:FuncJet:=expFJ angLm

def aPlus(g h:ℝ)(p:Point):ℂ:=
    (-2:ℂ)*(angBoth p*angRY g h p*angRY g h p*angE1 h p)+
    (-2:ℂ)*(angBoth p*angRX g h p*angRY g h p*angE2 h p)+
    2*(angLeft p*angRY g h p*angE1 h p)+2*(angRight p*angRY g h p*angE1 h p)+
    angRight p*angRho g h p*angRY g h p*angRY g h p*angE1 h p
def aMinus(g h:ℝ)(p:Point):ℂ:=
    angRight p*angRho g h p*angRX g h p*angRX g h p*angEm h p
def aZero(g h:ℝ)(p:Point):ℂ:=
    2*(angBoth p*angRX g h p*angRY g h p)+
    (-4:ℂ)*(angXRight p*angRY g h p)+
    (-2:ℂ)*(angRight p*angRho g h p*angRX g h p*angRY g h p)

def jPlus(g:ℝ):FuncJet:=
    fjScale (-2) (jBoth*jRY g*jRY g*jE1)+
    fjScale (-2) (jBoth*jRX g*jRY g*jE2)+
    fjScale 2 (jLeft*jRY g*jE1)+fjScale 2 (jRight*jRY g*jE1)+
    jRight*jRho g*jRY g*jRY g*jE1
def jMinus(g:ℝ):FuncJet:=jRight*jRho g*jRX g*jRX g*jEm
def jZero(g:ℝ):FuncJet:=fjScale 2 (jBoth*jRX g*jRY g)+fjScale (-4) (jXRight*jRY g)+
    fjScale (-2) (jRight*jRho g*jRX g*jRY g)
def jKPlus(g:ℝ):FuncJet:=⟨fun p=>regularK (g*uPoint p),fun p=>4*I*uC p,fun p=>2*I*(uC p)^2⟩
def jKMinus(g:ℝ):FuncJet:=⟨fun p=>regularK (g*(-uPoint p)),fun p=>4*I*(-uC p),fun p=>2*I*(-uC p)^2⟩
def jKZero(g:ℝ):FuncJet:=fjConst (fun p=>regularK (g*uPoint p))

def angularDensity(g h:ℝ)(p:Point):ℂ:=
    aPlus g h p*hKernel g uPoint h p+aMinus g h p*hKernel g (fun p=>-uPoint p) h p+
    aZero g h p*regularK (g*uPoint p)
def angularJet(g:ℝ):FuncJet:=jPlus g*jKPlus g+jMinus g*jKMinus g+jZero g*jKZero g

def RXE(g:ℝ)(G:0<g):FuncExpansion (g/2) (angRX g) (jRX g):=angleRxExpansion g G
def RYE(g:ℝ)(G:0<g):FuncExpansion (g/2) (angRY g) (jRY g):=angleRyExpansion g G
def RhoE(g:ℝ)(G:0<g):FuncExpansion (g/2) (angRho g) (jRho g):=angleRhoExpansion g G
def BothE(r:ℝ):FuncExpansion r (fun _ p=>angBoth p) jBoth:=fjConstE r _ angBoth_cont
def LeftE(r:ℝ):FuncExpansion r (fun _ p=>angLeft p) jLeft:=fjConstE r _ angLeft_cont
def RightE(r:ℝ):FuncExpansion r (fun _ p=>angRight p) jRight:=fjConstE r _ angRight_cont
def XRightE(r:ℝ):FuncExpansion r (fun _ p=>angXRight p) jXRight:=fjConstE r _ angXRight_cont
def E1E(r:ℝ):FuncExpansion r angE1 jE1:=expExpansion r _ angL1_cont
def E2E(r:ℝ):FuncExpansion r angE2 jE2:=expExpansion r _ angL2_cont
def EmE(r:ℝ):FuncExpansion r angEm jEm:=expExpansion r _ angLm_cont

def PlusE(g:ℝ)(G:0<g):FuncExpansion (g/2) (aPlus g) (jPlus g):=
  fjAddE (fjAddE (fjAddE (fjAddE
    (fjScaleE (fjMulE (fjMulE (fjMulE (BothE _) (RYE g G)) (RYE g G)) (E1E _)) (-2))
    (fjScaleE (fjMulE (fjMulE (fjMulE (BothE _) (RXE g G)) (RYE g G)) (E2E _)) (-2)))
    (fjScaleE (fjMulE (fjMulE (LeftE _) (RYE g G)) (E1E _)) 2))
    (fjScaleE (fjMulE (fjMulE (RightE _) (RYE g G)) (E1E _)) 2))
    (fjMulE (fjMulE (fjMulE (fjMulE (RightE _) (RhoE g G)) (RYE g G)) (RYE g G)) (E1E _))
def MinusE(g:ℝ)(G:0<g):FuncExpansion (g/2) (aMinus g) (jMinus g):=
  fjMulE (fjMulE (fjMulE (fjMulE (RightE _) (RhoE g G)) (RXE g G)) (RXE g G)) (EmE _)
def ZeroE(g:ℝ)(G:0<g):FuncExpansion (g/2) (aZero g) (jZero g):=
  fjAddE (fjAddE
    (fjScaleE (fjMulE (fjMulE (BothE _) (RXE g G)) (RYE g G)) 2)
    (fjScaleE (fjMulE (XRightE _) (RYE g G)) (-4)))
    (fjScaleE (fjMulE (fjMulE (fjMulE (RightE _) (RhoE g G)) (RXE g G)) (RYE g G)) (-2))
def KPlusE(g:ℝ):FuncExpansion (g/2) (hKernel g uPoint) (jKPlus g):=
  hKernelExpansion (g/2) g uPoint uPoint_cont
def KMinusE(g:ℝ):FuncExpansion (g/2) (hKernel g (fun p=>-uPoint p)) (jKMinus g):=by
  convert hKernelExpansion (g/2) g (fun p=>-uPoint p) uPoint_cont.neg using 1
  · funext p;unfold jKMinus uC;push_cast;ring
  · funext p;unfold jKMinus uC;push_cast;ring
  · funext p;unfold jKMinus uC;push_cast;ring
def KZeroE(g:ℝ):FuncExpansion (g/2) (fun _ p=>regularK (g*uPoint p)) (jKZero g):=
  fjConstE _ _ (regularK_cont.comp (uPoint_cont.const_mul _))

def angularExpansion(g:ℝ)(G:0<g):FuncExpansion (g/2) (angularDensity g) (angularJet g):=
  fjAddE (fjAddE (fjMulE (PlusE g G) (KPlusE g)) (fjMulE (MinusE g G) (KMinusE g)))
    (fjMulE (ZeroE g G) (KZeroE g))

#print axioms angularExpansion
end AdS5CFT4.Localization.CurvatureNotebookBessel
