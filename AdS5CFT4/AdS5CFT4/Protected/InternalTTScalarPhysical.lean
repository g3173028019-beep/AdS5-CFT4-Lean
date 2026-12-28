import AdS5CFT4.Protected.InternalTTScalarMetricJet
/-! The complex trilinear polarization used in the measured
angular overlap is the complexification of four genuine real
metric-density derivatives. In particular its nonzero sign is
not an assumption about the KK angular selection. P is the
original sigma-model coupling times the unchanged volume; B=L^-2
in the physical sphere metric. External derivatives contribute
only an unchanged block D with zero first TT variation. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT.Cubic
open Complex Real MeasureTheory Finset
open InternalTwo

def jet(P B D:ℝ)(H:Metric6)(v w:Axis→ℂ):ℝ:=deriv (originalDensity P B D H v w) 0
def complexJet(P B D:ℝ)(x:Chart6)(v w:Axis→ℂ):ℂ:=
 (jet P B D (Hre x) v w:ℂ)-I*jet P B D (Hre x) (fun i=>I*v i) w+
 I*((jet P B D (Him x) v w:ℂ)-I*jet P B D (Him x) (fun i=>I*v i) w)

lemma pair_im(H:Metric6)(v w:Axis→ℂ):
 pairR H (fun i=>I*v i) w= -(∑i:Axis,∑j:Axis,H i j*(v i*w j).im):=by
 unfold pairR
 simp_rw [mul_assoc,Complex.I_mul_re,mul_neg,sum_neg_distrib]

theorem complex_original_jet(P B D:ℝ)(x:Chart6)(v w:Axis→ℂ):
 complexJet P B D x v w=(2*P*B:ℝ)*(∑i:Axis,∑j:Axis,(V x i*V x j)*v i*w j):=by
 unfold complexJet jet
 simp_rw [(physical_metric_kinetic_jet P B D (Hre x) (trace_re x) _ _).deriv,
   (physical_metric_kinetic_jet P B D (Him x) (trace_im x) _ _).deriv,pair_im]
 unfold pairR Hre Him
 push_cast
 simp only [mul_neg,sub_neg_eq_add,mul_add,mul_sum,←sum_add_distrib]
 apply sum_congr rfl;intro i _
 apply sum_congr rfl;intro j _
 have R:((V x i*V x j).re:ℂ)+I*(V x i*V x j).im=V x i*V x j:=by
   rw [mul_comm I];exact Complex.re_add_im _
 have W:((v i*w j).re:ℂ)+I*(v i*w j).im=v i*w j:=by
   rw [mul_comm I];exact Complex.re_add_im _
 calc
   _= (2*P*B:ℝ)*(((V x i*V x j).re:ℂ)+I*(V x i*V x j).im)*(((v i*w j).re:ℂ)+I*(v i*w j).im):=by push_cast;ring
   _=_:=by rw [R,W];push_cast;ring

def vertexJet(P B D:ℝ)(x:Chart6)(k m:ℕ):ℂ:=
 complexJet P B D x (tangentGrad ac6 k x) (tangentGrad bc6 m x)

theorem physical_measured_k2_vertex(P B D:ℝ):
 (∫s:RoundFive.S,vertexJet P B D (sphereCart s) 2 2 ∂RoundFive.angular)=
 -(8/3:ℂ)*(P:ℂ)*B*(π:ℂ)^3:=by
 unfold vertexJet
 simp_rw [complex_original_jet]
 change (∫s:RoundFive.S,(↑(2*P*B):ℂ)*angularVertex 2 2
   (sphereCart s) ∂RoundFive.angular)=_
 rw [integral_const_mul,measured_degree_two_vertex]
 push_cast;ring

theorem physical_measured_k1_selection(P B D:ℝ):
 (∫s:RoundFive.S,vertexJet P B D (sphereCart s) 1 1 ∂RoundFive.angular)=0:=by
 unfold vertexJet
 simp_rw [complex_original_jet]
 change (∫s:RoundFive.S,(↑(2*P*B):ℂ)*angularVertex 1 1
   (sphereCart s) ∂RoundFive.angular)=_
 rw [integral_const_mul,measured_degree_one_vertex,mul_zero]

#print axioms complex_original_jet
#print axioms physical_measured_k2_vertex
#print axioms physical_measured_k1_selection
end AdS5CFT4.Protected.KK.InternalTT.Cubic
