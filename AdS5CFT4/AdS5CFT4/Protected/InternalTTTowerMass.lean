import AdS5CFT4.Protected.InternalTTPhysical
/-! Generic internal TT harmonic mass from the original ten-dimensional
Einstein and RR rows in the same normal-frame jet formalism. For
actual rough eigenvalue k(k+4)−2 the tidal correction restores
m²L²=k(k+4). The chart-to-normal-frame identification is explicit
as in the original k=2 theorem; not a nonlinear truncation. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT
open Real Matrix Finset
open AdS5CFT4.Gauge.IIBLinear
open AdS5CFT4.Gauge.IIBLinear.GL
open AdS5CFT4.Gauge.IIBProduct (I J M MM block)

theorem actual_internal_tower_rows{g:M}(hg:g.det≠0)(E S:DDMat I)(P:ModeJet)
 (tt:TTJet (1:M) P)(tt2:TTSecond (1:M) P.H E P.F)(L:ℝ)(k:ℕ)
 (ein:∀i j:I,ricciJet (1:M) 0 E i j=(4/L^2)*(1:M) i j)
 (round:∀i a j q:I,lowerRiemann E i a j q=((1:M) i j*(1:M) a q-(1:M) i q*(1:M) a j)/L^2)
 (rough:∀i j:I,roughLaplacian (1:M) (normalHessian (1:M) P.H E P.F) i j=
   -(((k:ℝ)*((k:ℝ)+4)-2)/L^2)*P.H i j):
 (∀i j:I,sphereModeResidual (1:M) g E S P L (.inl i) (.inl j)=
    (((k:ℝ)*((k:ℝ)+4)/L^2)*P.Y-angularLaplacian g P)*P.H i j/2)∧
 (∀i j:I,sphereModeResidual (1:M) g E S P L (.inr i) (.inr j)=0)∧
 (∀i j:I,sphereModeResidual (1:M) g E S P L (.inl i) (.inr j)=0)∧
 (∀i j:I,sphereModeResidual (1:M) g E S P L (.inr i) (.inl j)=0):=by
 have ht:P.H.trace=0:=by
   have T:((1:M)⁻¹*P.H).trace=0:=(actual_mode_trace (1:M) P).trans tt.trace0
   simpa using T
 obtain ⟨A,B,C,D⟩:=actual_TT_product_rows (g:=(1:M)) (by simp) hg E S P tt
 refine ⟨?_,?_,?_,?_⟩
 · intro i j
   unfold sphereModeResidual
   rw [A,TT_Ricci_lichnerowicz (1:M) P.H E P.F (by simp) tt2 (4/L^2) ein]
   unfold shiftedLichnerowicz
   rw [rough,round_unit_tidal P.H E L ht tt2.tensorSymm round]
   change P.Y*((-(-(((k:ℝ)*((k:ℝ)+4)-2)/L^2)*P.H i j)-2*(-P.H i j/L^2))/2+
     4/L^2*P.H i j)-angularLaplacian g P*P.H i j/2-(4/L^2)*(P.Y*P.H i j)=_
   ring
 · intro i j;rw [sphereModeResidual,B];simp [internalRRMode,AdS5CFT4.Gauge.IIBProduct.block]
 · intro i j;rw [sphereModeResidual,C];simp [internalRRMode,AdS5CFT4.Gauge.IIBProduct.block]
 · intro i j;rw [sphereModeResidual,D];simp [internalRRMode,AdS5CFT4.Gauge.IIBProduct.block]

theorem boundary_tower_dimension(k:ℕ)(Δ:ℝ):Δ*(Δ-4)=(k:ℝ)*((k:ℝ)+4) ↔ Δ=(k:ℝ)+4∨Δ= -(k:ℝ):=by
 constructor
 · intro H
   have E:(Δ-((k:ℝ)+4))*(Δ+(k:ℝ))=0:=by nlinarith
   rcases mul_eq_zero.mp E with E|E
   · left;linarith
   · right;linarith
 · rintro (rfl|rfl) <;>ring

theorem physical_tower_dimension(k:ℕ)(K:2≤k)(Δ:ℝ)(P:0≤Δ):
 Δ*(Δ-4)=(k:ℝ)*((k:ℝ)+4)↔Δ=(k:ℝ)+4:=by
 rw [boundary_tower_dimension]
 have H:2≤(k:ℝ):=by exact_mod_cast K
 constructor
 · rintro (h|h)
   · exact h
   · linarith
 · intro h;exact Or.inl h

theorem physical_internal_tower_equivalence(s g H:Coord I→M)(Y:Coord I→ℝ)(x:Coord J)
 (unitS:s (leftCoord x)=1)(hg:(g (rightCoord x)).det≠0)
 (normalS:metricPart s (leftCoord x)=0)(normalG:metricPart g (rightCoord x)=0)
 (hH:Smooth1 H)(hY:SmoothScalar1 Y)(hH2:Smooth2 H)(hY2:SmoothScalar2 Y)
 (base1:Smooth1 (baseProduct s g))(base2:Smooth2 (baseProduct s g))
 (mode1:Smooth1 (modeProduct H Y))(mode2:Smooth2 (modeProduct H Y))
 (L:ℝ)(k:ℕ)(tt:TTJet (1:M) (fieldJet H Y x))
 (tt2:TTSecond (1:M) (fieldJet H Y x).H (metricSecond s (leftCoord x)) (fieldJet H Y x).F)
 (round:∀i a j q:I,lowerRiemann (metricSecond s (leftCoord x)) i a j q=
    ((1:M) i j*(1:M) a q-(1:M) i q*(1:M) a j)/L^2)
 (rough:∀i j:I,roughLaplacian (1:M)
    (normalHessian (1:M) (fieldJet H Y x).H (metricSecond s (leftCoord x)) (fieldJet H Y x).F) i j=
   -(((k:ℝ)*((k:ℝ)+4)-2)/L^2)*(fieldJet H Y x).H i j)
 (nonzero:∃i j:I,(fieldJet H Y x).H i j≠0):
 (∀i j:J,deriv (fun t=>actualSphereResidual s g H Y x L t i j) 0=0) ↔
 angularLaplacian (g (rightCoord x)) (fieldJet H Y x)= ((k:ℝ)*((k:ℝ)+4)/L^2)*(fieldJet H Y x).Y:=by
 have hs:(s (leftCoord x)).det≠0:=by rw [unitS];simp
 have F(i j:J):deriv (fun t=>actualSphereResidual s g H Y x L t i j) 0=
    sphereModeResidual (1:M) (g (rightCoord x)) (metricSecond s (leftCoord x))
      (metricSecond g (rightCoord x)) (fieldJet H Y x) L i j:=by
   rw [←unitS]
   exact (true_residual_jet s g H Y x hs hg normalS normalG hH hY hH2 hY2 base1 base2 mode1 mode2 L i j).deriv
 have E:=round_unit_ricci (metricSecond s (leftCoord x)) L tt2.metricJetSymm round
 obtain ⟨A,B,C,D⟩:=actual_internal_tower_rows hg (metricSecond s (leftCoord x))
   (metricSecond g (rightCoord x)) (fieldJet H Y x) tt tt2 L k E round rough
 simp_rw [F]
 constructor
 · intro h
   obtain ⟨i,j,hn⟩:=nonzero
   have J:(((k:ℝ)*((k:ℝ)+4)/L^2)*(fieldJet H Y x).Y-
     angularLaplacian (g (rightCoord x)) (fieldJet H Y x))*(fieldJet H Y x).H i j/2=0:=(A i j).symm.trans (h (.inl i) (.inl j))
   have Q:= (mul_eq_zero.mp ((div_eq_zero_iff.mp J).resolve_right (by norm_num))).resolve_right hn
   exact (sub_eq_zero.mp Q).symm
 · intro h i j
   cases i with
   | inl i=>cases j with
     | inl j=>rw [A,h,sub_self,zero_mul,zero_div]
     | inr j=>exact C i j
   | inr i=>cases j with
     | inl j=>exact D i j
     | inr j=>exact B i j

#print axioms actual_internal_tower_rows
#print axioms physical_tower_dimension
#print axioms physical_internal_tower_equivalence
end AdS5CFT4.Protected.KK.InternalTT
