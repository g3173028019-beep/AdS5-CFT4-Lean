import AdS5CFT4.Perturbative.OctagonLadderIntegral
/-! The first three actual symmetric scalar ladder periods,
evaluated by genuine odd Fermi reflection and exact Bose moments.
No use of the published small-m expansion as an assumption. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Octagon
open Real Set Filter MeasureTheory
open AdS5CFT4.Perturbative.BES (zeta zetaPos)
open scoped Topology

def P1(h:ℝ):ℝ:=h^2+2*zeta 2
def P2(h:ℝ):ℝ:=h^4/4+3*zeta 2*h^2+(21/2)*zeta 4
def P3(h:ℝ):ℝ:=h^6/36+(5/6)*zeta 2*h^4+(35/2)*zeta 4*h^2+(155/4)*zeta 6

def phi1(t:ℝ):ℝ:=2*duIntegral 1 t
def phi2(t:ℝ):ℝ:=duIntegral 3 t
def phi3(t:ℝ):ℝ:=duIntegral 5 t/6

theorem oneMoment:(∫x in Ioi 0,fermiMom 1 x)=zeta 2/2:=by
  rw [fermi_eval 1 (by decide)]
  ring_nf

theorem threeMoment:(∫x in Ioi 0,fermiMom 3 x)=(21/4)*zeta 4:=by
  rw [fermi_eval 3 (by decide)]
  norm_num

theorem fiveMoment:(∫x in Ioi 0,fermiMom 5 x)=(465/4)*zeta 6:=by
  rw [fermi_eval 5 (by decide)]
  norm_num

theorem oddOne_integral(h:ℝ):
    (∫x in Ioi 0,plusPoly 1 h x-minusPoly 1 h x)=zeta 2:=by
  have E:(fun x:ℝ=>plusPoly 1 h x-minusPoly 1 h x)=fun x=>2*fermiMom 1 x:=by
    funext x;unfold plusPoly minusPoly fermiMom;ring
  rw [E,integral_const_mul,oneMoment]
  ring

theorem oddThree_integral(h:ℝ):
    (∫x in Ioi 0,plusPoly 3 h x-minusPoly 3 h x)=3*zeta 2*h^2+(21/2)*zeta 4:=by
  have E:(fun x:ℝ=>plusPoly 3 h x-minusPoly 3 h x)=
      fun x=>6*h^2*fermiMom 1 x+2*fermiMom 3 x:=by
    funext x;unfold plusPoly minusPoly fermiMom;ring
  rw [E,integral_add ((fermiMom_L1 1).const_mul _) ((fermiMom_L1 3).const_mul _),
    integral_const_mul,integral_const_mul,oneMoment,threeMoment]
  ring

theorem oddFive_integral(h:ℝ):
    (∫x in Ioi 0,plusPoly 5 h x-minusPoly 5 h x)=
      5*zeta 2*h^4+105*zeta 4*h^2+(465/2)*zeta 6:=by
  have E:(fun x:ℝ=>plusPoly 5 h x-minusPoly 5 h x)=
      fun x=>10*h^4*fermiMom 1 x+20*h^2*fermiMom 3 x+2*fermiMom 5 x:=by
    funext x;unfold plusPoly minusPoly fermiMom;ring
  have C:IntegrableOn (fun x:ℝ=>10*h^4*fermiMom 1 x+20*h^2*fermiMom 3 x) (Ioi 0):=
    ((fermiMom_L1 1).const_mul _).add ((fermiMom_L1 3).const_mul _)
  rw [E,integral_add C ((fermiMom_L1 5).const_mul _),
    integral_add ((fermiMom_L1 1).const_mul _) ((fermiMom_L1 3).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,oneMoment,threeMoment,fiveMoment]
  ring

theorem phi1_exact(h:ℝ)(H:0<h):
    phi1 (massRatio h)=discriminantInv h*(P1 h-4*shiftedInt 1 (-h)):=by
  unfold phi1 P1
  rw [duIntegral_reflection 1 h H]
  have E:=odd_reflection 1 h H.le (by decide)
  rw [oddOne_integral] at E
  push_cast at E
  linear_combination (2*discriminantInv h)*E

theorem phi2_exact(h:ℝ)(H:0<h):
    phi2 (massRatio h)=discriminantInv h*(P2 h-2*shiftedInt 3 (-h)):=by
  unfold phi2 P2
  rw [duIntegral_reflection 3 h H]
  have E:=odd_reflection 3 h H.le (by decide)
  rw [oddThree_integral] at E
  push_cast at E
  linear_combination (discriminantInv h)*E

theorem phi3_exact(h:ℝ)(H:0<h):
    phi3 (massRatio h)=discriminantInv h*(P3 h-shiftedInt 5 (-h)/3):=by
  unfold phi3 P3
  rw [duIntegral_reflection 5 h H]
  have E:=odd_reflection 5 h H.le (by decide)
  rw [oddFive_integral] at E
  push_cast at E
  linear_combination (discriminantInv h/6)*E

#print axioms phi1_exact
#print axioms phi2_exact
#print axioms phi3_exact
end AdS5CFT4.Perturbative.Octagon
