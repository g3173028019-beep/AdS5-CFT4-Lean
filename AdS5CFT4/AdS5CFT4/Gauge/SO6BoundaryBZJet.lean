import AdS5CFT4.Gauge.SO6BoundaryBZ
/-! Original local canonical and BZ boundary forms have
actual ordinary coordinate derivatives, verified from
the existing true chiral curvature and component jets.
This binds the descent identities to a differentiable
matrix gauge field, not independent assigned coefficients. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6CS.Boundary4
open AdS5CFT4.Gauge.SO6CS Matrix

theorem jet_scale {A:ℝ→Mat}{D:Mat}{t:ℝ}(hA:Jet A D t)(c:ℂ):
    Jet (fun s=>c•A s) (c•D) t:=by
  intro i j
  exact (hA i j).const_mul c

theorem actual_a3_jet {A:ℝ→One}{P:Two}{a:Ix}{t:ℝ}
    (hA:∀i,Jet (fun z=>A z i) (P a i) t)(i j k:Ix):
    Jet (fun z=>a3 (A z) i j k) (a3Jet (A t) P a i j k) t:=by
  unfold a3 a3Jet a2
  exact actual_jet12 hA (fun j k=>actual_jet11 hA hA j k) i j k

theorem actual_canonical3_jet {A:ℝ→One}{P:ℝ→Two}{Q:Three}{t:ℝ}{a:Ix}
    (hA:∀i,Jet (fun z=>A z i) (P t a i) t)
    (hP:∀i j,Jet (fun z=>P z i j) (Q a i j) t)(i j k:Ix):
    Jet (fun z=>canonical3 (A z) (P z) i j k)
      (canonical3Jet (A t) (P t) Q a i j k) t:=by
  have D(j k:Ix):Jet (fun z=>da (P z) j k) (dda Q a j k) t:=
    jet_sub (hP j k) (hP k j)
  have J:=actual_jet12 hA D i j k
  have K:=actual_a3_jet hA i j k
  exact jet_add J (jet_scale K (1/2))

theorem actual_BZ3_jet {A:ℝ→One}{P:ℝ→Two}{Q:Three}{t:ℝ}{a:Ix}
    (hA:∀i,Jet (fun z=>A z i) (P t a i) t)
    (hP:∀i j,Jet (fun z=>P z i j) (Q a i j) t)(i j k:Ix):
    Jet (fun z=>bz3 (A z) (P z) i j k) (bz3Jet (A t) (P t) Q a i j k) t:=by
  have D(j k:Ix):Jet (fun z=>F (A z) (P z) j k) (dF (A t) (P t) Q a j k) t:=
    actual_dF hA hP j k
  have J:=actual_jet12 hA D i j k
  have K:=actual_jet21 D hA i j k
  exact jet_sub (jet_add J K) (jet_scale (actual_a3_jet hA i j k) (1/2))
#print axioms actual_canonical3_jet
#print axioms actual_BZ3_jet
end AdS5CFT4.Gauge.SO6CS.Boundary4
