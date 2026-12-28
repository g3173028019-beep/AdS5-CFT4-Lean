import AdS5CFT4.Gauge.CartanDualExterior
/-! Original symmetric Cartan CS versus the gauge-safe
asymmetric primitive. The difference is the actual local
d(A∧C∧F_other) boundary term, not a reassigned coefficient
without an explicit source counterterm. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanDual
open CartanChiral (Idx Pnt One Two wedge4 wedge5)
def theta(A B:One)(F:Two):Four:=wedge4 (w11 A B) F
def thetaJet(A B:One)(F:Two)(P R:Two)(Q:Three):Five:=fun s i j k l=>
  theta (P s) B F i j k l+theta A (R s) F i j k l+theta A B (Q s) i j k l

def dTop(Q:Five):ℝ:=Q 0 1 2 3 4-Q 1 0 2 3 4+Q 2 0 1 3 4-Q 3 0 1 2 4+Q 4 0 1 2 3

def w113(A B:One)(D:Three):ℝ:=
  w11 A B 0 1*D 2 3 4-w11 A B 0 2*D 1 3 4+
  w11 A B 0 3*D 1 2 4-w11 A B 0 4*D 1 2 3+
  w11 A B 1 2*D 0 3 4-w11 A B 1 3*D 0 2 4+
  w11 A B 1 4*D 0 2 3+w11 A B 2 3*D 0 1 4-
  w11 A B 2 4*D 0 1 3+w11 A B 3 4*D 0 1 2

theorem w5_even(A:One)(F G:Two):wedge5 A F G=wedge5 A G F:=by
  unfold wedge5 wedge4;ring

theorem theta_exterior(A B:One)(F:Two)(P R:Two)(Q:Three):
    dTop (thetaJet A B F P R Q)=
      wedge5 B (d1 P) F-wedge5 A (d1 R) F+w113 A B (d2 Q):=by
  unfold dTop thetaJet theta wedge5 wedge4 w113 w11 d1 d2
  ring

theorem actual_theta_jet {A B:ℝ→One}{F:ℝ→Two}{t:ℝ}{P R:One}{Q:Two}
    (JA:∀i,HasDerivAt (fun s=>A s i) (P i) t)
    (JB:∀i,HasDerivAt (fun s=>B s i) (R i) t)
    (JF:∀i j,HasDerivAt (fun s=>F s i j) (Q i j) t)(i j k l:Idx):
    HasDerivAt (fun s=>theta (A s) (B s) (F s) i j k l)
      (theta P (B t) (F t) i j k l+theta (A t) R (F t) i j k l+
        theta (A t) (B t) Q i j k l) t:=by
  have W (i j:Idx):HasDerivAt (fun s=>w11 (A s) (B s) i j)
      (w11 P (B t) i j+w11 (A t) R i j) t:=by
    unfold w11
    apply (((JA i).mul (JB j)).sub ((JA j).mul (JB i))).congr_deriv
    ring
  unfold theta wedge4
  apply (((((W i j).mul (JF k l)).sub ((W i k).mul (JF j l))).add
    ((W i l).mul (JF j k))).add ((W k l).mul (JF i j)) |>.sub
    ((W j l).mul (JF i k)) |>.add ((W j k).mul (JF i l))).congr_deriv
  ring

def symmetricCS(c:ℝ)(A B C:One)(PA PB PC:Two):ℝ:=
  -c*(wedge5 A (d1 PB) (d1 PC)+wedge5 B (d1 PC) (d1 PA)+wedge5 C (d1 PA) (d1 PB))
def gaugeSafeCS(c:ℝ)(A:One)(PB PC:Two):ℝ:=
  -3*c*wedge5 A (d1 PB) (d1 PC)

/-- Both B,C can be kept gauge invariant in this Bardeen scheme;
the entire mixed anomaly is placed on A. -/
theorem actual_Bardeen(c:ℝ)(A B C:One)(PA PB PC:Two)(QB QC:Three)
    (closedB:∀i j k,d2 QB i j k=0)(closedC:∀i j k,d2 QC i j k=0):
    symmetricCS c A B C PA PB PC=
      gaugeSafeCS c A PB PC-
      c*(dTop (thetaJet A B (d1 PC) PA PB QC)+dTop (thetaJet A C (d1 PB) PA PC QB)):=by
  rw [theta_exterior,theta_exterior]
  unfold w113 symmetricCS gaugeSafeCS
  simp only [closedB,closedC,mul_zero,zero_add,add_zero,sub_zero]
  rw [w5_even B (d1 PC) (d1 PA),w5_even A (d1 PC) (d1 PB)]
  ring

#print axioms theta_exterior
#print axioms actual_theta_jet
#print axioms actual_Bardeen
end AdS5CFT4.Gauge.CartanDual
