import AdS5CFT4.Protected.TauDiskBulkVertex
import AdS5CFT4.Protected.MultipletCrossMoment
import AdS5CFT4.Protected.FourPointCrossing

/-! Four-source quartic tau sigma contact in a common genuine Mellin
strip. Order the external points (x,y,w,v) with w-charges at x,w,
conjugate charges at y,v. The two complementary crossed channels
are the U,V profiles; the same-charge k-channel is absent from the
original local action. Its equivalent polynomial follows on shell.
The result is only the nonlinear tau sigma contact contribution
(not its graviton exchange or an interacting CFT equality). -/
noncomputable section
namespace AdS5CFT4.Protected.Tau.Disk.Four
open Real MeasureTheory
open AdS5CFT4.Protected.Witten Witten.Contact Witten.Contact.Four
open Witten.Contact.Four.Mellin Witten.Contact.Four.Derivative MultipletCross
def sigmaProfile(d:ℝ)(uv:Pair):ℝ:=-8*(dProfile d uv+tProfile d uv)
lemma complementary{d:ℝ}(hd:1<d){x y w v:Witten.E4}(h:separated x y w v):
    (∫ P,vertex d w x v y P ∂halfSpace 4)=∫ P,vertex d x w y v P ∂halfSpace 4:=by
  have H:separated w v x y:=by
    rcases h with ⟨ab,ac,ad,bc,bd,cd⟩
    exact ⟨cd,ac.symm,bc.symm,ad.symm,bd.symm,ab⟩
  rw [physical_vertex hd H,physical_vertex hd h]
  unfold U V
  rw [dist_comm w x,dist_comm v y,dist_comm w y,dist_comm v x]
  ring_nf
lemma opposite_swap (x y w v:Witten.E4):
    U x v w y=V x y w v ∧ V x v w y=U x y w v:=by
  constructor
  · unfold U V;rw [dist_comm w y,dist_comm v y]
  · unfold U V;rw [dist_comm v w,dist_comm v y]
theorem physical_sigma_profile {x y w v:Witten.E4}(h:separated x y w v):
    bulkContact x w y v=((dist x w*dist y v)^2)⁻¹^(4:ℝ)*
      sigmaProfile 4 (U x y w v,V x y w v):=by
  have H:separated x v w y:=⟨h.2.2.1,h.2.1,h.1,h.2.2.2.2.2.symm,h.2.2.2.2.1.symm,h.2.2.2.1.symm⟩
  have J:separated x w y v:=⟨h.2.1,h.1,h.2.2.1,h.2.2.2.1.symm,h.2.2.2.2.2,h.2.2.2.2.1⟩
  have D:1<(4:ℝ):=by norm_num
  rw [original_integrated_vertices J,complementary D h,complementary D H,
      physical_vertex D h,physical_vertex D H]
  rw [(opposite_swap x y w v).1,(opposite_swap x y w v).2,dist_comm v y]
  unfold sigmaProfile tProfile dProfile
  simp only [Prod.swap_prod_mk,Prod.fst,Prod.snd]
  ring
lemma sigma_mellin_L1 (b:Strip):
    Integrable (fun u=>weight b.s b.t u*sigmaProfile b.d u) pairs:=by
  apply ((d_L1 b).add (t_L1 b)).const_mul (-8) |>.congr
  filter_upwards with u
  simp only [sigmaProfile,Pi.add_apply];ring
theorem sigma_contact_mellin (b:Strip)(h:b.d=4):
    (∫ uv,weight b.s b.t uv*sigmaProfile 4 uv ∂pairs)=
      (8*pairPolynomial 4 b.k*amplitude 4)*gammaW b:=by
  have S:(∫ uv,weight b.s b.t uv*dProfile b.d uv ∂pairs)=
      pairPolynomial b.d b.s*amplitude b.d*gammaW b:=derivative_mellin b
  have T:=t_moment b
  rw [←h]
  have E(u:Pair):weight b.s b.t u*sigmaProfile b.d u=
      -8*(weight b.s b.t u*dProfile b.d u+weight b.s b.t u*tProfile b.d u):=by
    unfold sigmaProfile;ring
  simp_rw [E]
  rw [integral_const_mul,integral_add (d_L1 b) (t_L1 b),S,T]
  have K:pairPolynomial b.d b.s+pairPolynomial b.d b.t+pairPolynomial b.d b.k=0:=by
    rw [channel_polynomial_sum,h];norm_num
  linear_combination -8*amplitude b.d*gammaW b*K
theorem absolute_stripped_polynomial (s:ℝ):
    8*pairPolynomial 4 s*amplitude 4=(10*π^2/27)*(16-12*s):=by
  unfold pairPolynomial amplitude
  have G4:Gamma 4=6:=by rw [show (4:ℝ)=((3:ℕ):ℝ)+1 by norm_num,Gamma_nat_eq_factorial];norm_num
  have G6:Gamma 6=120:=by rw [show (6:ℝ)=((5:ℕ):ℝ)+1 by norm_num,Gamma_nat_eq_factorial];norm_num
  norm_num [G4,G6]
  ring
#print axioms physical_sigma_profile
#print axioms sigma_contact_mellin
end AdS5CFT4.Protected.Tau.Disk.Four
