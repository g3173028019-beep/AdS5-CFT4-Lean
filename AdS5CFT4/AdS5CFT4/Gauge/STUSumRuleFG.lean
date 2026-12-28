import AdS5CFT4.Gauge.STUSumRuleJets
import AdS5CFT4.Moduli.STUHorizon
/-! Physical planar three-charge STU FG expansion, arbitrary M and
independent q_i. Unit L=1, z=1/r. Write z=ζ S(ζ²),
S=1+a u+b u², q=z²=u S². Actual metric radial/source coefficients
are functions of real u. Second-order jets are true calculus around
u=0 (not symbolic series substitution). -/
noncomputable section
namespace AdS5CFT4.Gauge.STUSumRule
open Real Filter Set AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.RenyiDisplacement
open scoped Topology
def S1(Q:Charge):ℝ:=Q 0+Q 1+Q 2
def S2(Q:Charge):ℝ:=Q 0*Q 1+Q 0*Q 2+Q 1*Q 2
def spread(Q:Charge):ℝ:=(Q 0-Q 1)^2+(Q 0-Q 2)^2+(Q 1-Q 2)^2
def S(a b u:ℝ):ℝ:=1+a*u+b*u^2
def Sd(a b u:ℝ):ℝ:=1+3*a*u+5*b*u^2
def Z(a b u:ℝ):ℝ:=u*(S a b u)^2
def Harm(Q:Charge)(x:ℝ):ℝ:=(1+Q 0*x)*(1+Q 1*x)*(1+Q 2*x)
def h(Q:Charge)(a b u:ℝ):ℝ:=Harm Q (Z a b u)
def disc(Q:Charge)(M a b u:ℝ):ℝ:=h Q a b u-M*(Z a b u)^2
def radial(Q:Charge)(M a b u:ℝ):ℝ:=(Sd a b u/S a b u)^2*(h Q a b u)^(1/3:ℝ)/disc Q M a b u
def space(Q:Charge)(a b u:ℝ):ℝ:=(h Q a b u)^(1/3:ℝ)/(S a b u)^2
def timeAbs(Q:Charge)(M a b u:ℝ):ℝ:=disc Q M a b u*(h Q a b u)^(-2/3:ℝ)/(S a b u)^2
theorem true_z_jet(a b ζ:ℝ):HasDerivAt (fun t=>t*S a b (t^2)) (Sd a b (ζ^2)) ζ:=by
  unfold S Sd
  have D:=((hasDerivAt_id' ζ).add ((hasDerivAt_pow 3 ζ).const_mul a)).add ((hasDerivAt_pow 5 ζ).const_mul b)
  convert D using 1
  · funext z;simp only [Pi.add_apply];ring
  · norm_num;ring
theorem Z_jet(a b:ℝ):Jet2 (Z a b) 0 1 (2*a):=by
  unfold Z S
  convert Jet2.idJet.mul ((Jet2.polynomial 1 a b).sq) using 1 <;>ring
theorem h_jet(Q:Charge)(a b:ℝ):Jet2 (h Q a b) 1 (S1 Q) (2*a*S1 Q+S2 Q):=by
  have X:=Z_jet a b
  have J(i:Fin 3):Jet2 (fun u=>1+Q i*Z a b u) 1 (Q i) (2*a*Q i):=by
    convert (Jet2.constant 1).add (X.smul (Q i)) using 1 <;>ring
  unfold h Harm S1 S2
  convert (((J 0).mul (J 1)).mul (J 2)) using 1 <;>ring
theorem disc_jet(Q:Charge)(M a b:ℝ):Jet2 (disc Q M a b) 1 (S1 Q) (2*a*S1 Q+S2 Q-M):=by
  unfold disc
  convert (h_jet Q a b).sub ((Z_jet a b).sq.smul M) using 1 <;>ring
theorem Sd_ratio(a b:ℝ):Jet2 (fun u=>Sd a b u/S a b u) 1 (2*a) (4*b-2*a^2):=by
  unfold Sd S
  convert (Jet2.polynomial 1 (3*a) (5*b)).unitDivide (Jet2.polynomial 1 a b) using 1 <;>ring
theorem radial_jet(Q:Charge)(M a b:ℝ):
    Jet2 (radial Q M a b) 1 (4*a-2*S1 Q/3)
      (8*b+M-4*a*S1 Q+5*(S1 Q)^2/9-2*S2 Q/3):=by
  have R:Jet2 (fun u=>(Sd a b u/S a b u)^2) 1 (4*a) (8*b):=by
    convert (Sd_ratio a b).sq using 1 <;>ring
  unfold radial
  have J:=R.mul ((h_jet Q a b).unitPower (1/3))
  norm_num at J
  convert J.unitDivide (disc_jet Q M a b) using 1 <;>ring
theorem den_jet(a b:ℝ):Jet2 (fun u=>(S a b u)^2) 1 (2*a) (a^2+2*b):=by
  unfold S
  convert (Jet2.polynomial 1 a b).sq using 1 <;>ring
theorem space_jet(Q:Charge)(a b:ℝ):
    Jet2 (space Q a b) 1 (S1 Q/3-2*a) (3*a^2-2*b-(S1 Q)^2/9+S2 Q/3):=by
  unfold space
  convert ((h_jet Q a b).unitPower (1/3)).unitDivide (den_jet a b) using 1 <;>ring
theorem time_jet(Q:Charge)(M a b:ℝ):
    Jet2 (timeAbs Q M a b) 1 (S1 Q/3-2*a) (3*a^2-2*b-M-(S1 Q)^2/9+S2 Q/3):=by
  unfold timeAbs
  have J:=(disc_jet Q M a b).mul ((h_jet Q a b).unitPower (-2/3))
  norm_num at J
  convert J.unitDivide (den_jet a b) using 1 <;>ring
def alpha(Q:Charge):ℝ:=S1 Q/6
def beta(Q:Charge)(M:ℝ):ℝ:= -M/8+(S1 Q)^2/72+S2 Q/12
theorem actual_FG_coefficient_choice(Q:Charge)(M:ℝ):
    Jet2 (radial Q M (alpha Q) (beta Q M)) 1 0 0:=by
  convert radial_jet Q M (alpha Q) (beta Q M) using 1 <;>simp only [alpha,beta] <;>ring
theorem actual_FG_coefficient_unique(Q:Charge)(M a b:ℝ)
    (R:Jet2 (radial Q M a b) 1 0 0):a=alpha Q∧b=beta Q M:=by
  have H:=radial_jet Q M a b
  have E:=R.first.unique H.first
  have F:=R.second.unique H.second
  have A:a=alpha Q:=by unfold alpha;linarith
  refine ⟨A,?_⟩
  rw [A] at F
  simp only [alpha,beta] at F ⊢
  ring_nf at F ⊢
  linarith
def a4(Q:Charge)(M:ℝ):ℝ:=3*M/4+spread Q/36
def b4(Q:Charge)(M:ℝ):ℝ:=M/4-spread Q/36
theorem actual_FG_space(Q:Charge)(M:ℝ):Jet2 (space Q (alpha Q) (beta Q M)) 1 0 (b4 Q M):=by
  convert space_jet Q (alpha Q) (beta Q M) using 1 <;>simp only [alpha,beta,b4,S1,S2,spread] <;>ring
theorem actual_FG_time(Q:Charge)(M:ℝ):Jet2 (timeAbs Q M (alpha Q) (beta Q M)) 1 0 (-a4 Q M):=by
  convert time_jet Q M (alpha Q) (beta Q M) using 1 <;>simp only [alpha,beta,a4,S1,S2,spread] <;>ring
#print axioms true_z_jet
#print axioms actual_FG_coefficient_unique
#print axioms actual_FG_space
#print axioms actual_FG_time
end AdS5CFT4.Gauge.STUSumRule
