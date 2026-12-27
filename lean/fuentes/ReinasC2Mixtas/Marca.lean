import ReinasC2Mixtas.Ternas

/-! Apéndice C. Tres identidades, un enlace de campo y una marca axial. -/
namespace ReinasC2Mixtas.Marca

open Finset Filter Topology ReinasCoste ReinasCoste.Diagrama
open ReinasC2Cierre.Pares
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 2400

variable (F M : Fam)

/-- El sitio 0 tiene cuatro puertos. El de familia F se empareja con la
marca M. Los tres restantes se emparejan por identidad con el sitio 1. -/
def red : Diagrama where
  q := 2
  dirs := fun i => if i = 0 then univ else if i = 1 then univ.erase F else ∅
  m := 0
  fam := fun _ => .R
  puertos := fun _ => 0
  marca := some M
  par := fun p => match p with
    | .sitio 0 G => if G = F then .marca else .sitio 1 G
    | .sitio 1 G => if G = F then .sitio 1 G else .sitio 0 G
    | .marca => .sitio 0 F
    | v => v
  tipo := fun v => if v = .sitio 0 F ∨ v = .marca then .campo else .identidad

theorem casos (v : Puerto) : v ∈ (red F M).Puertos ↔
    v = .marca ∨ v = .sitio 0 F ∨
      ∃ G ∈ univ.erase F, v = .sitio 0 G ∨ v = .sitio 1 G := by
  cases v with
  | marca => simp [marca_mem,red]
  | nudo => simp [nudo_mem,red]
  | sitio k G =>
    rw [sitio_mem]
    rcases k with _|(_|k)
    · by_cases h : G = F <;> simp [red,h]
    · simp [red]
    · simp [red]

theorem valido (hM : M = .R ∨ M = .C) : (red F M).Valido := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    change i < 2 at hi
    interval_cases i
    · right
      change (univ : Finset Fam).card = 4
      decide
    · left
      exact Doble.tres F
  · intro i hi
    change 2 ≤ i at hi
    simp [red,show i ≠ 0 by omega,show i ≠ 1 by omega]
  · intro κ hκ
    exact (Nat.not_lt_zero κ hκ).elim
  · exact fun _ _ => ⟨rfl,rfl⟩
  · intro G hG
    have : M = G := Option.some.inj hG
    rwa [← this]
  · intro v hv
    rcases (casos F M v).mp hv with rfl|rfl|⟨G,hG,rfl|rfl⟩
    · simp [red,sitio_mem]
    · simp [red,marca_mem]
    · simp [red,(mem_erase.mp hG).1,sitio_mem]
    · simp [red,(mem_erase.mp hG).1,sitio_mem]
  · intro v hv
    cases v with
    | marca => exact (hv ((marca_mem _).mpr rfl)).elim
    | nudo => exact ⟨rfl,rfl⟩
    | sitio k G =>
      rcases k with _|(_|k)
      · exact (hv ((sitio_mem _ _ _).mpr ⟨Nat.zero_lt_two,mem_univ _⟩)).elim
      · have h : G = F := by simpa [sitio_mem,red] using hv
        simp [red,h]
      · simp [red]
  · intro v hv
    rcases (casos F M v).mp hv with rfl|rfl|⟨G,hG,rfl|rfl⟩
    · simp [red]
    · simp [red]
    · simp [red,(mem_erase.mp hG).1,famP,Puerto.esNudo]
    · simp [red,(mem_erase.mp hG).1,famP,Puerto.esNudo]

theorem conexo : (red F M).Conexo := by
  refine ⟨⟨.marca,(marca_mem _).mpr rfl⟩,?_⟩
  rintro T h ⟨v,hv,hT⟩
  obtain ⟨G,hG⟩ := card_pos.mp (show 0 < (univ.erase F).card by rw [Doble.tres]; decide)
  have h0 := h (.sitio 0 G) ((sitio_mem _ _ _).mpr ⟨Nat.zero_lt_two,mem_univ _⟩)
  have h1 := h (.sitio 1 G) ((sitio_mem _ _ _).mpr ⟨Nat.one_lt_two,hG⟩)
  have hm := h .marca ((marca_mem _).mpr rfl)
  have hf := h (.sitio 0 F) ((sitio_mem _ _ _).mpr ⟨Nat.zero_lt_two,mem_univ _⟩)
  simp [red,Puerto.vertice,(mem_erase.mp hG).1] at h0 h1 hm hf
  have ht : Vertice.sitio 0 ∈ T := by
    rcases (casos F M v).mp hv with rfl|rfl|⟨J,_,rfl|rfl⟩ <;>
      first | exact hT | exact hm hT | exact h1 hT
  intro w hw
  rcases (casos F M w).mp hw with rfl|rfl|⟨J,_,rfl|rfl⟩ <;>
    first | exact ht | exact hf ht | exact h0 ht

/-- El orden archivado comienza el enlace de campo en la fila si F = R
y en la marca para las tres familias restantes. -/
def extremo (F : Fam) : Puerto := if F = .R then .sitio 0 F else .marca

theorem distinto : extremo F ∉ (univ.erase F).image (Puerto.sitio 0) := by
  simp only [mem_image]
  rintro ⟨G,hG,h⟩
  unfold extremo at h
  split at h
  · cases h
    exact (mem_erase.mp hG).1 rfl
  · cases h

theorem primero : (red F M).primeros =
    insert (extremo F) ((univ.erase F).image (Puerto.sitio 0)) := by
  ext v
  rw [primeros,mem_filter,casos,mem_insert,mem_image]
  constructor
  · rintro ⟨hv,ho⟩
    rcases hv with rfl|rfl|⟨G,hG,rfl|rfl⟩
    · left
      cases F <;> first | rfl | (simp [red,Puerto.orden,Fam.codigo] at ho)
    · left
      cases F <;> first | rfl | (simp [red,Puerto.orden,Fam.codigo] at ho)
    · exact Or.inr ⟨G,hG,rfl⟩
    · have hn := (mem_erase.mp hG).1
      simp [red,hn,Puerto.orden] at ho
  · rintro (rfl|⟨G,hG,rfl⟩)
    · cases F <;> simp [red,extremo,Puerto.orden,Fam.codigo]
    · refine ⟨Or.inr (Or.inr ⟨G,hG,Or.inl rfl⟩),?_⟩
      exact ReinasC2Cierre.Pares.Par.antes G G |>.trans_le
        (by simp [red,(mem_erase.mp hG).1])

theorem costeUno : (red F M).coste = 1 := by
  have hr : (red F M).rango = 2 := by
    apply Doble.rango F _ rfl
    intro G hG
    simp [Unido,red,(mem_erase.mp hG).1]
  have hk : (red F M).k = 1 := by
    have he : (red F M).Puertos.filter (fun p =>
        (red F M).tipo p = .campo ∧ p.orden < ((red F M).par p).orden) =
        (red F M).primeros.filter (fun p => (red F M).tipo p = .campo) := by
      ext p
      simp [primeros,and_comm,and_assoc,and_left_comm]
    have ha : (red F M).tipo (extremo F) = .campo := by
      cases F <;> rfl
    have hb : ((univ.erase F).image (Puerto.sitio 0)).filter
        (fun p => (red F M).tipo p = .campo) = ∅ := by
      rw [filter_eq_empty_iff]
      intro p hp
      obtain ⟨G,hG,rfl⟩ := mem_image.mp hp
      simp [red,(mem_erase.mp hG).1]
    rw [k,he,primero,filter_insert,if_pos ha,hb]
    exact card_singleton _
  have hf : (red F M).f = 0 := by simp [f,red]
  rw [coste,hr,hf,hk]
  simp [xb,red]

theorem factores (T : Tablero) (hs : ∀ a b, T.d a b = T.d b a)
    (pos : Fin 2 → Fin T.n × Fin T.n) (μ : ℤ) :
    (∏ p ∈ (red F M).primeros, (red F M).entrada T pos (fun κ => κ.elim0) μ p) =
      -(if pos 0 = pos 1 then 1 else 0) * T.d (M,μ) (T.linea F (pos 0)) := by
  have he : (red F M).entrada T pos (fun κ => κ.elim0) μ (extremo F) =
      T.d (M,μ) (T.linea F (pos 0)) := by
    cases F
    · exact hs (T.linea .R (pos 0)) (M,μ)
    · rfl
    · rfl
    · rfl
  have hi (G : Fam) (hG : G ∈ univ.erase F) :
      (red F M).entrada T pos (fun κ => κ.elim0) μ (.sitio 0 G) =
        -delta (T.linea G (pos 0)) (T.linea G (pos 1)) := by
    simp [entrada,lineaP,red,Puerto.esNudo,(mem_erase.mp hG).1]
  rw [primero,prod_insert (distinto F),he,
    prod_image (fun _ _ _ _ h => by cases h; rfl),prod_congr rfl hi,Doble.producto,mul_comm]

/-- Carga de una familia de casilla F contra una familia axial M. -/
def carga (T : Tablero) (F M : Fam) :=
  ∑ e : Fin T.n × Fin T.n, (T.x e.1 e.2)^2 *
    ∑ μ ∈ T.lineas M, (1 / (2*T.s)) * T.d (M,μ) (T.linea F e)

theorem peso (T : Tablero) (hs : ∀ a b, T.d a b = T.d b a) :
    valor T (red F M) = -1/2 * carga T F M := by
  let lam : Fin (red F M).m → ℤ := fun κ => κ.elim0
  haveI : IsEmpty (Fin (red F M).m) := by change IsEmpty (Fin 0); infer_instance
  have hpi : Fintype.piFinset
      (fun κ : Fin (red F M).m => T.lineas ((red F M).fam κ)) = {lam} := by
    ext l
    simp only [Fintype.mem_piFinset,IsEmpty.forall_iff,true_iff,mem_singleton]
    funext κ
    exact isEmptyElim κ
  have hq : ((red F M).q.factorial : ℝ) = 2 := by
    change ((Nat.factorial 2 : ℕ) : ℝ) = 2
    norm_num [Nat.factorial]
  have hm : ((red F M).m.factorial : ℝ) = 1 := by
    change ((Nat.factorial 0 : ℕ) : ℝ) = 1
    norm_num
  have hL : (red F M).lineasMarca T = T.lineas M := rfl
  have hP : (red F M).pesoMarca T = 1 / (2*T.s) := rfl
  let g := fun x : Fin T.n × Fin T.n =>
    ∑ μ ∈ T.lineas M, (1 / (2*T.s)) * T.d (M,μ) (T.linea F x)
  have haux := suma_doble_g T (fun x _ => g x)
  rw [valor,hpi,hq,hm,hL,hP]
  simp only [sum_singleton,Finset.prod_of_isEmpty,mul_one]
  change (1:ℝ) / 2 * (∑ pos : Fin 2 → Fin T.n × Fin T.n,
    ∑ μ ∈ T.lineas M, (∏ i, T.x (pos i).1 (pos i).2) * (1 / (2*T.s)) *
      ∏ p ∈ (red F M).primeros, (red F M).entrada T pos lam μ p) =
    -1/2 * ∑ e : Fin T.n × Fin T.n, (T.x e.1 e.2)^2 * g e
  rw [← haux,show (-1:ℝ)/2 = (1:ℝ)/2 * (-1) by ring,mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun pos _ => ?_
  simp only [g,mul_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [factores F M T hs]
  ring

/-- La ley de malla del diagrama marcado da la tasa de la carga multiplicada por n. -/
theorem porFamilia (h : M = .R ∨ M = .C) :
    ∃ s : ℝ, ReinasExistencia.Plano (fun n => (n:ℝ) * carga (tabla n) F M) s := by
  obtain ⟨c,K,f,hT,hf⟩ := ReinasPuente.tablasRaiz
  obtain ⟨s,hs⟩ := l4DiagramaDesde c K f ReinasConjunto.tablaRaiz hT hf
    (red F M) (valido F M h) (conexo F M)
  refine ⟨-2*s,fc_plano_congr ?_ (fc_plano_mul (fc_plano_const (-2)) hs)⟩
  intro n _
  have hsym : ∀ a b, (tabla n).d a b = (tabla n).d b a :=
    ReinasC2Mixtas.Ternas.Terna.simetria n
  rw [costeUno]
  change -2 * ((n:ℝ)^1 * valor (tabla n) (red F M)) = _
  rw [peso F M _ hsym]
  ring

end
end ReinasC2Mixtas.Marca
