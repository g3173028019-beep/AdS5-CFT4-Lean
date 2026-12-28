import AdS5CFT4.SUSY.AdSKosmannSpecialWave
/-! All six actual Lorentz Killing fields on the same Poincare-AdS
patch and their coordinate-derived spin rotations. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.Kosmann
def lorentz(i j:Fin 4)(q:XVec):XVec:=fun b=>
 η i.castSucc*q i.castSucc*de b j.castSucc-η j.castSucc*q j.castSucc*de b i.castSucc
def lJet(i j:Fin 4):JMat:=fun a b=>
 η i.castSucc*de a i.castSucc*de b j.castSucc-η j.castSucc*de a j.castSucc*de b i.castSucc
theorem lorentz_jet(i j:Fin 4)(q:XVec)(a b:Fin 5):
 HasDerivAt (fun t:ℝ=>lorentz i j (coordinatePath q a t) b) (lJet i j a b) 0:=by
 unfold lorentz lJet
 convert ((((coordinate_jet q a i.castSucc).const_mul (η i.castSucc)).mul_const (de b j.castSucc)).sub
  (((coordinate_jet q a j.castSucc).const_mul (η j.castSucc)).mul_const (de b i.castSucc))) using 1
lemma lorentz_rad(i j:Fin 4)(q:XVec):lorentz i j q rid=0:=by
 simp [lorentz,de,Ne.symm (boundary_ne i),Ne.symm (boundary_ne j)]
lemma lorentz_weight(i j:Fin 4)(a b:Fin 5):
 η b*lJet i j a b=η i.castSucc*η j.castSucc*
   (de a i.castSucc*de b j.castSucc-de a j.castSucc*de b i.castSucc):=by
 unfold lJet
 linear_combination η i.castSucc*de a i.castSucc*eta_delta b j.castSucc-
  η j.castSucc*de a j.castSucc*eta_delta b i.castSucc
theorem lorentz_killing {L z:ℝ}(hL:0<L)(hz:0<z)(i j:Fin 4)(q:XVec)(a b:Fin 5):
 covX L z (lorentz i j q) (lJet i j) a b+covX L z (lorentz i j q) (lJet i j) b a=0:=by
 rw [killing_read hL hz,lorentz_rad,lorentz_weight,lorentz_weight]
 ring
lemma lorentz_skew(i j:Fin 4)(a b:Fin 5):
 coordSkew (lJet i j) a b=
 2*η i.castSucc*η j.castSucc*
  (de a i.castSucc*de b j.castSucc-de a j.castSucc*de b i.castSucc):=by
 rw [coordSkew,lorentz_weight,lorentz_weight]
 ring
def lorentzSpin(i j:Fin 4):M:=
 (1/4:ℂ) • (gLower i.castSucc*gLower j.castSucc-gLower j.castSucc*gLower i.castSucc)
lemma deltaPair(i j:Fin 5):
 (∑a:Fin 5,∑b:Fin 5,((de a i:ℂ)*(de b j:ℂ)) • (ga a*ga b))=ga i*ga j:=by
 have H(a:Fin 5):(∑b:Fin 5,((de a i:ℂ)*(de b j:ℂ)) • (ga a*ga b))=
   (de a i:ℂ) • (ga a*ga j):=by
  rw [show (∑b:Fin 5,((de a i:ℂ)*(de b j:ℂ)) • (ga a*ga b))=
      ∑b:Fin 5,if b=j then (de a i:ℂ) • (ga a*ga b) else 0 by
    apply Finset.sum_congr rfl;intro b hb
    by_cases E:b=j <;>simp [de,E]]
  simp
 simp_rw [H]
 rw [show (∑a:Fin 5,(de a i:ℂ) • (ga a*ga j))=
     ∑a:Fin 5,if a=i then ga a*ga j else 0 by
    apply Finset.sum_congr rfl;intro a ha
    by_cases E:a=i <;>simp [de,E]]
 simp
lemma deltaPairSub(i j:Fin 5):
 (∑a:Fin 5,∑b:Fin 5,((de a i:ℂ)*(de b j:ℂ)-(de a j:ℂ)*(de b i:ℂ)) • (ga a*ga b))=
   ga i*ga j-ga j*ga i:=by
 simp_rw [sub_smul,Finset.sum_sub_distrib]
 rw [deltaPair,deltaPair]
theorem lorentz_spin(i j:Fin 4):coordSpin (lJet i j)=lorentzSpin i j:=by
 unfold coordSpin spinSkew lorentzSpin
 simp_rw [lorentz_skew]
 push_cast
 simp_rw [mul_smul,←Finset.smul_sum]
 rw [deltaPairSub]
 simp only [gLower,RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_mul_assoc,mul_smul_comm,
    smul_smul,smul_sub]
 module
lemma comm_cliff(A B C:M):
 (A*B-B*A)*C-C*(A*B-B*A)=
 A*(B*C+C*B)-(A*C+C*A)*B-B*(A*C+C*A)+(B*C+C*B)*A:=by noncomm_ring
theorem lorentz_comm_gamma(i j:Fin 4)(q:XVec):
 lorentzSpin i j*gammaX q-gammaX q*lorentzSpin i j=
 ((η j.castSucc:ℂ)*(q j.castSucc:ℂ)) • gLower i.castSucc-
 ((η i.castSucc:ℂ)*(q i.castSucc:ℂ)) • gLower j.castSucc:=by
 unfold lorentzSpin
 rw [smul_mul_assoc,mul_smul_comm,←smul_sub,comm_cliff,gamma_swap,gamma_swap]
 simp only [smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_sub,smul_add,smul_smul]
 module
theorem lorentz_radial_comm(i j:Fin 4):lorentzSpin i j*rGamma=rGamma*lorentzSpin i j:=by
 have H:gammaX (point 0 1)=rGamma:=by
  unfold gammaX
  simp_rw [basepoint]
  rw [show (∑a:Fin 5,(de a rid:ℂ) • gLower a)=
     ∑a:Fin 5,if a=rid then gLower a else 0 by
       apply Finset.sum_congr rfl;intro a ha
       by_cases E:a=rid <;>simp [de,E]]
  simp [lower_radial]
 have E:=lorentz_comm_gamma i j (point 0 1)
 rw [H,point_x,point_x] at E
 simp only [Pi.zero_apply,Complex.ofReal_zero,mul_zero,zero_smul,sub_zero] at E
 exact sub_eq_zero.mp E
#print axioms lorentz_jet
#print axioms lorentz_killing
#print axioms lorentz_spin
#print axioms lorentz_comm_gamma
#print axioms lorentz_radial_comm
end AdS5CFT4.SUSY.IIBSpin.Kosmann
