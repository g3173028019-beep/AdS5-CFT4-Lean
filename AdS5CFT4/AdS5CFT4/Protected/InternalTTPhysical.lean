import AdS5CFT4.Protected.InternalTTField
/-! All original coordinate Einstein rows on the selected
sphere TT sector. A nonzero harmonic slot enforces the actual
five-dimensional scalar equation. Independent angular chart
calculations provide the frame-invariant input numerically;
a formal smooth coordinate atlas translating those fields
into arbitrary normal frames remains outside this local
normal-jet theorem. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT
open Real Matrix
open AdS5CFT4.Gauge.IIBLinear
open AdS5CFT4.Gauge.IIBLinear.GL
open AdS5CFT4.Gauge.IIBProduct (I J M MM block)

theorem physical_internal_scalar_equivalence(s g H:Coord I→M)(Y:Coord I→ℝ)(x:Coord J)
 (unitS:s (leftCoord x)=1)(hg:(g (rightCoord x)).det≠0)
 (normalS:metricPart s (leftCoord x)=0)(normalG:metricPart g (rightCoord x)=0)
 (hH:Smooth1 H)(hY:SmoothScalar1 Y)(hH2:Smooth2 H)(hY2:SmoothScalar2 Y)
 (base1:Smooth1 (baseProduct s g))(base2:Smooth2 (baseProduct s g))
 (mode1:Smooth1 (modeProduct H Y))(mode2:Smooth2 (modeProduct H Y))
 (L:ℝ)(tt:TTJet (1:M) (fieldJet H Y x))
 (tt2:TTSecond (1:M) (fieldJet H Y x).H (metricSecond s (leftCoord x)) (fieldJet H Y x).F)
 (round:∀i k j q:I,lowerRiemann (metricSecond s (leftCoord x)) i k j q=
    ((1:M) i j*(1:M) k q-(1:M) i q*(1:M) k j)/L^2)
 (rough:∀i j:I,roughLaplacian (1:M)
    (normalHessian (1:M) (fieldJet H Y x).H (metricSecond s (leftCoord x)) (fieldJet H Y x).F) i j=
   -(10/L^2)*(fieldJet H Y x).H i j)
 (nonzero:∃i j:I,(fieldJet H Y x).H i j≠0):
 (∀i j:J,deriv (fun t=>actualSphereResidual s g H Y x L t i j) 0=0) ↔
 angularLaplacian (g (rightCoord x)) (fieldJet H Y x)= (12/L^2)*(fieldJet H Y x).Y:=by
 have hs:(s (leftCoord x)).det≠0:=by rw [unitS];simp
 have F(i j:J):deriv (fun t=>actualSphereResidual s g H Y x L t i j) 0=
    sphereModeResidual (1:M) (g (rightCoord x)) (metricSecond s (leftCoord x))
      (metricSecond g (rightCoord x)) (fieldJet H Y x) L i j:=by
   rw [←unitS]
   exact (true_residual_jet s g H Y x hs hg normalS normalG hH hY hH2 hY2 base1 base2 mode1 mode2 L i j).deriv
 have E:=round_unit_ricci (metricSecond s (leftCoord x)) L tt2.metricJetSymm round
 obtain ⟨A,B,C,D⟩:=actual_internal_mode_rows hg (metricSecond s (leftCoord x))
   (metricSecond g (rightCoord x)) (fieldJet H Y x) tt tt2 L E round rough
 simp_rw [F]
 constructor
 · intro h
   obtain ⟨i,j,hn⟩:=nonzero
   exact (scalar_mass_from_nonzero_row L _ _ _ hn).mp ((A i j).symm.trans (h (.inl i) (.inl j)))
 · intro h i j
   cases i with
   | inl i=>cases j with
     | inl j=>rw [A,h,sub_self,zero_mul,zero_div]
     | inr j=>exact C i j
   | inr i=>cases j with
     | inl j=>exact D i j
     | inr j=>exact B i j

#print axioms physical_internal_scalar_equivalence
end AdS5CFT4.Protected.KK.InternalTT
