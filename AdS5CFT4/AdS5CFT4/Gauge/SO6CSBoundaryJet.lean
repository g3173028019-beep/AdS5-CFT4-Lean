import AdS5CFT4.Gauge.SO6CSBoundary
/-! The four-form boundary density really has the ordinary coordinate
derivatives used in dΘ. These are HasDerivAt statements along any
coordinate line of an actual differentiable field, not an arbitrary
assignment of curvature or boundary jets. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6CS
open Matrix

theorem thetaOne_jet {A B:ℝ→One}{P:ℝ→Two}{R:Two}{Q:Three}{t:ℝ}{a:Ix}
    (hA:∀i,Jet (fun s=>A s i) (P t a i) t)
    (hB:∀i,Jet (fun s=>B s i) (R a i) t)
    (hP:∀i j,Jet (fun s=>P s i j) (Q a i j) t)
    (i j k l:Ix):
    Jet (fun s=>thetaOne (A s) (B s) (P s) i j k l)
      (P t a i*B t j*P t k l+A t i*R a j*P t k l+A t i*B t j*Q a k l) t:=by
  unfold thetaOne
  have H:=jet_mul (jet_mul (hA i) (hB j)) (hP k l)
  simpa only [Matrix.add_mul] using H

theorem thetaTwo_jet {A B:ℝ→One}{P:ℝ→Two}{R:Two}{Q:Three}{t:ℝ}{a:Ix}
    (hA:∀i,Jet (fun s=>A s i) (P t a i) t)
    (hB:∀i,Jet (fun s=>B s i) (R a i) t)
    (hP:∀i j,Jet (fun s=>P s i j) (Q a i j) t)
    (i j k l:Ix):
    Jet (fun s=>thetaTwo (A s) (B s) (P s) i j k l)
      (P t a i*P t j k*B t l+A t i*Q a j k*B t l+A t i*P t j k*R a l) t:=by
  unfold thetaTwo
  have H:=jet_mul (jet_mul (hA i) (hP j k)) (hB l)
  simpa only [Matrix.add_mul] using H

theorem thetaThree_jet {A B:ℝ→One}{P R:Two}{t:ℝ}{a:Ix}
    (hA:∀i,Jet (fun s=>A s i) (P a i) t)
    (hB:∀i,Jet (fun s=>B s i) (R a i) t)
    (i j k l:Ix):
    Jet (fun s=>thetaThree (A s) (B s) i j k l)
      (P a i*A t j*A t k*B t l+A t i*P a j*A t k*B t l+
       A t i*A t j*P a k*B t l+A t i*A t j*A t k*R a l) t:=by
  unfold thetaThree
  have H:=jet_mul (jet_mul (jet_mul (hA i) (hA j)) (hA k)) (hB l)
  simpa only [Matrix.add_mul] using H
#print axioms thetaOne_jet
#print axioms thetaTwo_jet
#print axioms thetaThree_jet
end AdS5CFT4.Gauge.SO6CS
