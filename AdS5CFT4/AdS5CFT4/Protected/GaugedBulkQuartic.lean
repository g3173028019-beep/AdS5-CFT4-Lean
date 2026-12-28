import AdS5CFT4.Protected.GaugedLocalAction
/-! # Both choices of differentiated pair in the actual spacetime quartic
The two complementary choices agree as integrated diagrams for equal
external weights, proved by the actual cross-ratio representation; no
boundary integration by parts is implicit in that factor of two. -/
noncomputable section
namespace AdS5CFT4.Protected.GaugedScalar.Quartic
set_option backward.isDefEq.respectTransparency false
open Real MeasureTheory
open StressWick Witten Witten.Contact Witten.Contact.Four Witten.Contact.Four.Derivative Witten.Contact.Four.Mellin MultipletCross
abbrev Sp:=Witten.Contact.Four.E4
def pair (x y w v:Sp) (P:Point 4):=vertex 2 x w y v P+vertex 2 w x v y P
lemma permitted {x y w v:Sp} (h:separated x y w v):separated w v x y:=by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩:=h;exact ⟨cd,ac.symm,bc.symm,ad.symm,bd.symm,ab⟩
lemma crossOrder {x y w v:Sp} (h:separated x y w v):separated x w y v:=by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩:=h;exact ⟨ac,ab,ad,bc.symm,cd,bd⟩
lemma comp_vertex {x y w v:Sp} (h:separated x y w v):
    (∫ P,vertex 2 w x v y P ∂halfSpace 4)=∫ P,vertex 2 x w y v P ∂halfSpace 4:=by
  rw [physical_vertex (by norm_num) (permitted h),physical_vertex (by norm_num) h]
  unfold U V;rw [dist_comm w x,dist_comm v y,dist_comm w y,dist_comm v x];ring_nf
lemma pair_L1 {x y w v:Sp} (h:separated x y w v):Integrable (pair x y w v) (halfSpace 4):=
  (derivInt (crossOrder h)).add (derivInt (crossOrder (permitted h)))
lemma pair_integral {x y w v:Sp} (h:separated x y w v):
    (∫ P,pair x y w v P ∂halfSpace 4)=2*(∫ P,vertex 2 x w y v P ∂halfSpace 4):=by
  unfold pair;rw [integral_add (derivInt (crossOrder h)) (derivInt (crossOrder (permitted h))),comp_vertex h];ring
def bulkAction (a b c d:Y) (x y w v:Sp) (P:Point 4):ℂ:=
    -V4 a b c d*(density 2 x y w v P:ℂ)+(1/48:ℂ)*(D4 a b c d*(pair x y w v P:ℂ)+
    D4 a d c b*(pair x v w y P:ℂ)+D4 a c b d*(pair x w y v P:ℂ))
theorem actual_six_leg_integral {x y w v:Sp} (h:separated x y w v) (a b c d:Y):
    (∫ P,bulkAction a b c d x y w v P ∂halfSpace 4)=(common x y w v:ℂ)*shape a b c d (U x y w v,V x y w v):=by
  have H:separated x v w y:=⟨h.2.2.1,h.2.1,h.1,h.2.2.2.2.2.symm,h.2.2.2.2.1.symm,h.2.2.2.1.symm⟩
  have i:=((integrable_four (d:=2) (by norm_num) h).ofReal (𝕜:=ℂ)).const_mul (-V4 a b c d)
  have j:=((pair_L1 h).ofReal (𝕜:=ℂ)).const_mul (D4 a b c d)
  have m:=((pair_L1 H).ofReal (𝕜:=ℂ)).const_mul (D4 a d c b)
  have n:=((pair_L1 (crossOrder h)).ofReal (𝕜:=ℂ)).const_mul (D4 a c b d)
  have i4:=integral_add i (((j.add m).add n).const_mul (1/48:ℂ));have i3:=integral_add (j.add m) n;have i2:=integral_add j m
  simp only [Pi.add_apply,RCLike.ofReal_eq_complex_ofReal] at i4 i3 i2
  unfold bulkAction;rw [i4,integral_const_mul,integral_const_mul,i3,i2,integral_const_mul,integral_const_mul,integral_const_mul]
  simp_rw [integral_complex_ofReal]
  rw [show (∫ P,density 2 x y w v P ∂halfSpace 4)=D 2 x y w v by rfl,physical_contact (by norm_num) h,pair_integral h,
    pair_integral H,pair_integral (crossOrder h),physical_vertex (by norm_num) h,(crossed_vertices h).1,(crossed_vertices h).2,rpow_two]
  unfold common shape DProfile dProfile;dsimp only;push_cast;ring
end AdS5CFT4.Protected.GaugedScalar.Quartic
#print axioms AdS5CFT4.Protected.GaugedScalar.Quartic.actual_six_leg_integral
