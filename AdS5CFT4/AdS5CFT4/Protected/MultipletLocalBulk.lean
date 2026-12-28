import AdS5CFT4.Protected.MultipletLocalWitten
/-! # The single local contact profile is the integral of actual pointwise bulk vertices
Three pairings mark different pairs of boundary legs. The third one
carries the conformal prefactor (U^{-2}) before the Mellin transform. -/
noncomputable section
namespace AdS5CFT4.Protected.MultipletCross
open Real Set Filter MeasureTheory
open Witten Witten.Contact Witten.Contact.Four Witten.Contact.Four.Derivative Witten.Contact.Four.Mellin
def common (x y w v:Witten.Contact.Four.E4):ℝ:=(((dist x w*dist y v)^2)⁻¹)^2
def bulk (S T:ℝ) (x y w v:Witten.Contact.Four.E4) (P:Point 4):=
  (4*(1+S^2+T^2)-16*(S*T+S+T))/(π^2/2)*density 2 x y w v P+
  2/(π^2/2)*(S*T*vertex 2 x w y v P+S*vertex 2 x w v y P+T*vertex 2 x y w v P)
lemma derivInt {x y w v:Witten.Contact.Four.E4} (h:separated x y w v):Integrable (vertex 2 x y w v) (halfSpace 4):=by
  apply (((integrable_four (d:=2) (by norm_num) h).sub ((corr_integrable (d:=2) (by norm_num) h).const_mul 2)).const_mul ((2:ℝ)^2)).congr
  filter_upwards [positive_height] with P hz;exact (vertex_eq 2 x y w v hz).symm
theorem crossed_vertices {x y w v:Witten.Contact.Four.E4} (h:separated x y w v):
    let u:Pair:=(U x y w v,V x y w v)
    (∫ P,vertex 2 x w v y P ∂halfSpace 4)=common x y w v*tProfile 2 u ∧
    (∫ P,vertex 2 x y w v P ∂halfSpace 4)=common x y w v*kProfile 2 u:=by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩:=h
  have ht:separated x v w y:=⟨ad,ac,ab,cd.symm,bd.symm,bc.symm⟩
  have hk:separated x w y v:=⟨ac,ab,ad,bc.symm,cd,bd⟩
  have h1:U x v w y=V x y w v:=by unfold U V;rw [dist_comm w y,dist_comm v y]
  have h2:V x v w y=U x y w v:=by unfold U V;rw [dist_comm v w,dist_comm v y]
  have h3:U x w y v=(U x y w v)⁻¹:=by unfold U;rw [←inv_pow,inv_div]
  have h4:V x w y v=V x y w v*(U x y w v)⁻¹:=by
    unfold V U;rw [dist_comm w y];field_simp [(dist_pos.mpr ab).ne',(dist_pos.mpr ac).ne',(dist_pos.mpr bd).ne',(dist_pos.mpr cd).ne'] <;> ring
  have pos:0<U x y w v:=by unfold U;positivity [dist_pos.mpr ab,dist_pos.mpr ac,dist_pos.mpr bd,dist_pos.mpr cd]
  have e:common x w y v=common x y w v*(U x y w v)^(-(2:ℝ)):=by
    rw [rpow_neg pos.le,rpow_two];unfold common U
    field_simp [(dist_pos.mpr ab).ne',(dist_pos.mpr ac).ne',(dist_pos.mpr bd).ne',(dist_pos.mpr cd).ne'] <;> ring
  dsimp only
  constructor
  · rw [physical_vertex (by norm_num : (1:ℝ)<2) ht,h1,h2,dist_comm v y,rpow_two];rfl
  · rw [physical_vertex (by norm_num : (1:ℝ)<2) hk,h3,h4,rpow_two]
    change common x w y v*dProfile 2 (flip (U x y w v,V x y w v))=_
    rw [e];unfold kProfile;ring
theorem full_bulk {x y w v:Witten.Contact.Four.E4} (h:separated x y w v) (S T:ℝ):
    (∫ P,bulk S T x y w v P ∂halfSpace 4)=common x y w v*localShape S T (U x y w v,V x y w v):=by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩:=h
  have h:separated x y w v:=⟨ab,ac,ad,bc,bd,cd⟩
  have a:separated x w y v:=⟨ac,ab,ad,bc.symm,cd,bd⟩
  have b:separated x w v y:=⟨ac,ad,ab,cd,bc.symm,bd.symm⟩
  have i:=(integrable_four (d:=2) (by norm_num) h).const_mul ((4*(1+S^2+T^2)-16*(S*T+S+T))/(π^2/2))
  have j:=(derivInt a).const_mul (S*T);have p:=(derivInt b).const_mul S;have q:=(derivInt h).const_mul T
  have j3:=integral_add (j.add p) q;have j2:=integral_add j p;simp only [Pi.add_apply] at j3 j2
  have j4:=integral_add i (((j.add p).add q).const_mul (2/(π^2/2)));simp only [Pi.add_apply] at j4
  unfold bulk;rw [j4,integral_const_mul,integral_const_mul,j3,
    j2,integral_const_mul,integral_const_mul,integral_const_mul]
  rw [show (∫ P,density 2 x y w v P ∂halfSpace 4)=D 2 x y w v by rfl,physical_contact (by norm_num) h,physical_vertex (by norm_num) h,
    (crossed_vertices h).1,(crossed_vertices h).2,rpow_two]
  unfold localShape common dProfile DProfile;dsimp only;ring
end AdS5CFT4.Protected.MultipletCross
#print axioms AdS5CFT4.Protected.MultipletCross.full_bulk
