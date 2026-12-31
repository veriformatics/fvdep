/* The arithmetic on numbers past the small range: Lean's C of FvdepCore.Wasm.Number, proven
   (contract docs/contracts/U27-numbers.md). Made by `fvdep-dev wasm numbers`, never edited.
   Entries: of low compare add sub mul divide up down land lor xor log2 trailing;
   power gcd decimal iadd isub ineg imul itdiv itmod iediv iemod icompare ilow. */
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma push_macro("LEAN_EXPORT")
#undef LEAN_EXPORT
#define LEAN_EXPORT static
LEAN_EXPORT lean_object* fv_num_carryAt(lean_object* v_out_1_, size_t v_k_2_, uint64_t v_c_3_);
LEAN_EXPORT lean_object* fv_num_addMul(lean_object* v_out_31_, lean_object* v_a_32_, uint64_t v_q_33_, size_t v_i_34_, size_t v_k_35_, uint64_t v_c_36_);
LEAN_EXPORT lean_object* fv_num_borrowAt(lean_object* v_x_76_, size_t v_k_77_, uint64_t v_c_78_);
LEAN_EXPORT lean_object* fv_num_subMul(lean_object* v_x_102_, lean_object* v_b_103_, uint64_t v_q_104_, size_t v_i_105_, size_t v_k_106_, uint64_t v_c_107_);
LEAN_EXPORT size_t fv_num_lengthFrom(lean_object* v_a_142_, size_t v_n_143_);
LEAN_EXPORT lean_object* fv_num_copy(lean_object* v_a_158_, size_t v_i_159_, size_t v_n_160_, size_t v_more_161_);
LEAN_EXPORT lean_object* fv_num_trim(lean_object* v_a_179_);
LEAN_EXPORT lean_object* fv_num_nothing(lean_object* v_a_187_);
LEAN_EXPORT uint8_t fv_num_compareFrom(lean_object* v_a_192_, lean_object* v_b_193_, size_t v_n_194_);
LEAN_EXPORT uint64_t fv_num_window(lean_object* v_a_216_, size_t v_low_217_, size_t v_i_218_, uint64_t v_acc_219_);
LEAN_EXPORT lean_object* fv_num_divShort(lean_object* v_x_240_, uint64_t v_d_241_, size_t v_i_242_, uint64_t v_rest_243_);
LEAN_EXPORT uint8_t fv_num_smaller(lean_object* v_x_267_, lean_object* v_b_268_, size_t v_n_269_);
LEAN_EXPORT size_t fv_num_start(size_t v_n_281_, size_t v_low_282_);
LEAN_EXPORT uint64_t fv_num_guess(lean_object* v_x_293_, lean_object* v_b_294_, uint64_t v_top_295_, size_t v_n_296_);
LEAN_EXPORT lean_object* fv_num_divLong___redArg(lean_object* v_x_312_, lean_object* v_q_313_, lean_object* v_b_314_, uint64_t v_top_315_, size_t v_n_316_);
LEAN_EXPORT lean_object* fv_num_pad(lean_object* v_out_364_, size_t v_m_365_);
LEAN_EXPORT lean_object* fv_num_of(size_t v_room_377_, uint64_t v_n_378_);
LEAN_EXPORT uint64_t fv_num_low(lean_object* v_a_389_);
LEAN_EXPORT uint8_t fv_num_compare(lean_object* v_a_401_, lean_object* v_b_402_);
LEAN_EXPORT lean_object* fv_num_add(lean_object* v_a_414_, lean_object* v_b_415_);
LEAN_EXPORT lean_object* fv_num_sub(lean_object* v_a_436_, lean_object* v_b_437_);
LEAN_EXPORT size_t fv_num_six(lean_object* v_b_450_, size_t v_j_451_);
LEAN_EXPORT lean_object* fv_num_mulFrom(lean_object* v_out_462_, lean_object* v_a_463_, lean_object* v_b_464_, size_t v_j_465_);
LEAN_EXPORT lean_object* fv_num_mul(lean_object* v_a_480_, lean_object* v_b_481_);
LEAN_EXPORT lean_object* fv_num_divide(lean_object* v_a_495_, lean_object* v_b_496_);
LEAN_EXPORT lean_object* fv_num_up(lean_object* v_a_533_, uint64_t v_s_534_);
LEAN_EXPORT lean_object* fv_num_downFrom(lean_object* v_x_552_, uint64_t v_s_553_, uint64_t v_d_554_, size_t v_i_555_, uint64_t v_rest_556_);
LEAN_EXPORT lean_object* fv_num_down(lean_object* v_a_583_, lean_object* v_t_584_);
LEAN_EXPORT lean_object* fv_num_bitsFrom(lean_object* v_out_610_, lean_object* v_b_611_, uint8_t v_both_612_, uint8_t v_one_613_, size_t v_k_614_);
LEAN_EXPORT lean_object* fv_num_bits(lean_object* v_a_642_, lean_object* v_b_643_, uint8_t v_both_644_, uint8_t v_one_645_);
LEAN_EXPORT lean_object* fv_num_land(lean_object* v_a_664_, lean_object* v_b_665_);
LEAN_EXPORT lean_object* fv_num_lor(lean_object* v_a_672_, lean_object* v_b_673_);
LEAN_EXPORT lean_object* fv_num_xor(lean_object* v_a_679_, lean_object* v_b_680_);
LEAN_EXPORT uint64_t fv_num_log2(lean_object* v_a_687_);
LEAN_EXPORT uint64_t fv_num_zerosFrom(lean_object* v_a_703_, size_t v_i_704_);
LEAN_EXPORT uint64_t fv_num_trailing(lean_object* v_a_727_);
LEAN_EXPORT lean_object* fv_num_powerByte(lean_object* v_a_733_, lean_object* v_m_734_, uint8_t v_byte_735_, uint8_t v_j_736_, lean_object* v_acc_737_);
LEAN_EXPORT lean_object* fv_num_powerFrom(lean_object* v_a_759_, lean_object* v_m_760_, lean_object* v_e_761_, size_t v_i_762_, lean_object* v_acc_763_);
LEAN_EXPORT lean_object* fv_num_power(lean_object* v_a_779_, lean_object* v_e_780_, lean_object* v_m_781_);
LEAN_EXPORT lean_object* fv_num_gcd(lean_object* v_a_790_, lean_object* v_b_791_);
LEAN_EXPORT lean_object* fv_num_decimalFrom(lean_object* v_s_796_, size_t v_i_797_, lean_object* v_acc_798_);
LEAN_EXPORT lean_object* fv_num_decimal(lean_object* v_s_816_);
LEAN_EXPORT lean_object* fv_num_iadd(uint8_t v_x_822_, lean_object* v_a_823_, uint8_t v_y_824_, lean_object* v_b_825_);
LEAN_EXPORT lean_object* fv_num_isub(uint8_t v_x_842_, lean_object* v_a_843_, uint8_t v_y_844_, lean_object* v_b_845_);
LEAN_EXPORT lean_object* fv_num_ineg(uint8_t v_x_857_, lean_object* v_a_858_);
LEAN_EXPORT lean_object* fv_num_imul(uint8_t v_x_867_, lean_object* v_a_868_, uint8_t v_y_869_, lean_object* v_b_870_);
LEAN_EXPORT lean_object* fv_num_itdiv(uint8_t v_x_885_, lean_object* v_a_886_, uint8_t v_y_887_, lean_object* v_b_888_);
LEAN_EXPORT lean_object* fv_num_itmod(uint8_t v_x_903_, lean_object* v_a_904_, lean_object* v_b_905_);
LEAN_EXPORT lean_object* fv_num_iediv(uint8_t v_x_913_, lean_object* v_a_914_, uint8_t v_y_915_, lean_object* v_b_916_);
LEAN_EXPORT lean_object* fv_num_iemod(uint8_t v_x_942_, lean_object* v_a_943_, lean_object* v_b_944_);
LEAN_EXPORT uint8_t fv_num_icompare(uint8_t v_x_959_, lean_object* v_a_960_, uint8_t v_y_961_, lean_object* v_b_962_);
LEAN_EXPORT uint64_t fv_num_ilow(uint8_t v_x_987_, lean_object* v_d_988_);
LEAN_EXPORT lean_object* fv_num_carryAt(lean_object* v_out_1_, size_t v_k_2_, uint64_t v_c_3_){
_start:
{
uint64_t v___x_4_; uint8_t v___x_5_; 
v___x_4_ = 0ULL;
v___x_5_ = lean_uint64_dec_eq(v_c_3_, v___x_4_);
if (v___x_5_ == 0)
{
size_t v___x_6_; uint8_t v___x_7_; 
v___x_6_ = lean_sarray_size(v_out_1_);
v___x_7_ = lean_usize_dec_lt(v_k_2_, v___x_6_);
if (v___x_7_ == 0)
{
uint8_t v___x_8_; lean_object* v___x_9_; size_t v___x_10_; size_t v___x_11_; uint64_t v___x_12_; uint64_t v___x_13_; 
v___x_8_ = lean_uint64_to_uint8(v_c_3_);
v___x_9_ = lean_byte_array_push(v_out_1_, v___x_8_);
v___x_10_ = ((size_t)1ULL);
v___x_11_ = lean_usize_add(v_k_2_, v___x_10_);
v___x_12_ = 8ULL;
v___x_13_ = lean_uint64_shift_right(v_c_3_, v___x_12_);
v_out_1_ = v___x_9_;
v_k_2_ = v___x_11_;
v_c_3_ = v___x_13_;
goto _start;
}
else
{
uint8_t v___x_15_; uint64_t v___x_16_; uint64_t v_t_17_; uint8_t v___x_18_; lean_object* v___x_19_; size_t v___x_20_; size_t v___x_21_; uint64_t v___x_22_; uint64_t v___x_23_; 
v___x_15_ = lean_byte_array_uget(v_out_1_, v_k_2_);
v___x_16_ = lean_uint8_to_uint64(v___x_15_);
v_t_17_ = lean_uint64_add(v_c_3_, v___x_16_);
v___x_18_ = lean_uint64_to_uint8(v_t_17_);
v___x_19_ = lean_byte_array_uset(v_out_1_, v_k_2_, v___x_18_);
v___x_20_ = ((size_t)1ULL);
v___x_21_ = lean_usize_add(v_k_2_, v___x_20_);
v___x_22_ = 8ULL;
v___x_23_ = lean_uint64_shift_right(v_t_17_, v___x_22_);
v_out_1_ = v___x_19_;
v_k_2_ = v___x_21_;
v_c_3_ = v___x_23_;
goto _start;
}
}
else
{
return v_out_1_;
}
}
}
LEAN_EXPORT lean_object* fv_num_addMul(lean_object* v_out_31_, lean_object* v_a_32_, uint64_t v_q_33_, size_t v_i_34_, size_t v_k_35_, uint64_t v_c_36_){
_start:
{
size_t v___x_37_; uint8_t v___x_38_; 
v___x_37_ = lean_sarray_size(v_a_32_);
v___x_38_ = lean_usize_dec_lt(v_i_34_, v___x_37_);
if (v___x_38_ == 0)
{
lean_object* v___x_39_; 
v___x_39_ = fv_num_carryAt(v_out_31_, v_k_35_, v_c_36_);
return v___x_39_;
}
else
{
uint8_t v___x_40_; uint64_t v___x_41_; uint64_t v___x_42_; uint64_t v_t_43_; size_t v___x_44_; uint8_t v___x_45_; 
v___x_40_ = lean_byte_array_uget(v_a_32_, v_i_34_);
v___x_41_ = lean_uint8_to_uint64(v___x_40_);
v___x_42_ = lean_uint64_mul(v_q_33_, v___x_41_);
v_t_43_ = lean_uint64_add(v___x_42_, v_c_36_);
v___x_44_ = lean_sarray_size(v_out_31_);
v___x_45_ = lean_usize_dec_lt(v_k_35_, v___x_44_);
if (v___x_45_ == 0)
{
uint8_t v___x_46_; lean_object* v___x_47_; size_t v___x_48_; size_t v___x_49_; size_t v___x_50_; uint64_t v___x_51_; uint64_t v___x_52_; 
v___x_46_ = lean_uint64_to_uint8(v_t_43_);
v___x_47_ = lean_byte_array_push(v_out_31_, v___x_46_);
v___x_48_ = ((size_t)1ULL);
v___x_49_ = lean_usize_add(v_i_34_, v___x_48_);
v___x_50_ = lean_usize_add(v_k_35_, v___x_48_);
v___x_51_ = 8ULL;
v___x_52_ = lean_uint64_shift_right(v_t_43_, v___x_51_);
v_out_31_ = v___x_47_;
v_i_34_ = v___x_49_;
v_k_35_ = v___x_50_;
v_c_36_ = v___x_52_;
goto _start;
}
else
{
uint8_t v___x_54_; uint64_t v___x_55_; uint64_t v_t_56_; uint8_t v___x_57_; lean_object* v___x_58_; size_t v___x_59_; size_t v___x_60_; size_t v___x_61_; uint64_t v___x_62_; uint64_t v___x_63_; 
v___x_54_ = lean_byte_array_uget(v_out_31_, v_k_35_);
v___x_55_ = lean_uint8_to_uint64(v___x_54_);
v_t_56_ = lean_uint64_add(v_t_43_, v___x_55_);
v___x_57_ = lean_uint64_to_uint8(v_t_56_);
v___x_58_ = lean_byte_array_uset(v_out_31_, v_k_35_, v___x_57_);
v___x_59_ = ((size_t)1ULL);
v___x_60_ = lean_usize_add(v_i_34_, v___x_59_);
v___x_61_ = lean_usize_add(v_k_35_, v___x_59_);
v___x_62_ = 8ULL;
v___x_63_ = lean_uint64_shift_right(v_t_56_, v___x_62_);
v_out_31_ = v___x_58_;
v_i_34_ = v___x_60_;
v_k_35_ = v___x_61_;
v_c_36_ = v___x_63_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* fv_num_borrowAt(lean_object* v_x_76_, size_t v_k_77_, uint64_t v_c_78_){
_start:
{
uint64_t v___x_79_; uint8_t v___x_80_; 
v___x_79_ = 0ULL;
v___x_80_ = lean_uint64_dec_eq(v_c_78_, v___x_79_);
if (v___x_80_ == 0)
{
size_t v___x_81_; uint8_t v___x_82_; 
v___x_81_ = lean_sarray_size(v_x_76_);
v___x_82_ = lean_usize_dec_lt(v_k_77_, v___x_81_);
if (v___x_82_ == 0)
{
return v_x_76_;
}
else
{
uint8_t v_d_83_; uint8_t v___x_84_; uint8_t v___x_85_; lean_object* v___x_86_; size_t v___x_87_; size_t v___x_88_; uint64_t v___x_89_; uint64_t v___x_90_; uint64_t v___x_91_; uint64_t v___x_92_; uint64_t v___x_93_; uint64_t v___x_94_; 
v_d_83_ = lean_byte_array_uget(v_x_76_, v_k_77_);
v___x_84_ = lean_uint64_to_uint8(v_c_78_);
v___x_85_ = lean_uint8_sub(v_d_83_, v___x_84_);
v___x_86_ = lean_byte_array_uset(v_x_76_, v_k_77_, v___x_85_);
v___x_87_ = ((size_t)1ULL);
v___x_88_ = lean_usize_add(v_k_77_, v___x_87_);
v___x_89_ = 255ULL;
v___x_90_ = lean_uint64_add(v_c_78_, v___x_89_);
v___x_91_ = lean_uint8_to_uint64(v_d_83_);
v___x_92_ = lean_uint64_sub(v___x_90_, v___x_91_);
v___x_93_ = 8ULL;
v___x_94_ = lean_uint64_shift_right(v___x_92_, v___x_93_);
v_x_76_ = v___x_86_;
v_k_77_ = v___x_88_;
v_c_78_ = v___x_94_;
goto _start;
}
}
else
{
return v_x_76_;
}
}
}
LEAN_EXPORT lean_object* fv_num_subMul(lean_object* v_x_102_, lean_object* v_b_103_, uint64_t v_q_104_, size_t v_i_105_, size_t v_k_106_, uint64_t v_c_107_){
_start:
{
size_t v___x_108_; uint8_t v___x_109_; 
v___x_108_ = lean_sarray_size(v_b_103_);
v___x_109_ = lean_usize_dec_lt(v_i_105_, v___x_108_);
if (v___x_109_ == 0)
{
lean_object* v___x_110_; 
v___x_110_ = fv_num_borrowAt(v_x_102_, v_k_106_, v_c_107_);
return v___x_110_;
}
else
{
size_t v___x_111_; uint8_t v___x_112_; 
v___x_111_ = lean_sarray_size(v_x_102_);
v___x_112_ = lean_usize_dec_lt(v_k_106_, v___x_111_);
if (v___x_112_ == 0)
{
return v_x_102_;
}
else
{
uint8_t v___x_113_; uint64_t v___x_114_; uint64_t v___x_115_; uint64_t v_s_116_; uint8_t v_d_117_; uint8_t v___x_118_; uint8_t v___x_119_; lean_object* v___x_120_; size_t v___x_121_; size_t v___x_122_; size_t v___x_123_; uint64_t v___x_124_; uint64_t v___x_125_; uint64_t v___x_126_; uint64_t v___x_127_; uint64_t v___x_128_; uint64_t v___x_129_; 
v___x_113_ = lean_byte_array_uget(v_b_103_, v_i_105_);
v___x_114_ = lean_uint8_to_uint64(v___x_113_);
v___x_115_ = lean_uint64_mul(v_q_104_, v___x_114_);
v_s_116_ = lean_uint64_add(v___x_115_, v_c_107_);
v_d_117_ = lean_byte_array_uget(v_x_102_, v_k_106_);
v___x_118_ = lean_uint64_to_uint8(v_s_116_);
v___x_119_ = lean_uint8_sub(v_d_117_, v___x_118_);
v___x_120_ = lean_byte_array_uset(v_x_102_, v_k_106_, v___x_119_);
v___x_121_ = ((size_t)1ULL);
v___x_122_ = lean_usize_add(v_i_105_, v___x_121_);
v___x_123_ = lean_usize_add(v_k_106_, v___x_121_);
v___x_124_ = 255ULL;
v___x_125_ = lean_uint64_add(v_s_116_, v___x_124_);
v___x_126_ = lean_uint8_to_uint64(v_d_117_);
v___x_127_ = lean_uint64_sub(v___x_125_, v___x_126_);
v___x_128_ = 8ULL;
v___x_129_ = lean_uint64_shift_right(v___x_127_, v___x_128_);
v_x_102_ = v___x_120_;
v_i_105_ = v___x_122_;
v_k_106_ = v___x_123_;
v_c_107_ = v___x_129_;
goto _start;
}
}
}
}
LEAN_EXPORT size_t fv_num_lengthFrom(lean_object* v_a_142_, size_t v_n_143_){
_start:
{
size_t v___x_144_; size_t v___x_145_; size_t v___x_146_; uint8_t v___x_147_; 
v___x_144_ = ((size_t)1ULL);
v___x_145_ = lean_usize_sub(v_n_143_, v___x_144_);
v___x_146_ = lean_sarray_size(v_a_142_);
v___x_147_ = lean_usize_dec_lt(v___x_145_, v___x_146_);
if (v___x_147_ == 0)
{
size_t v___x_148_; 
v___x_148_ = ((size_t)0ULL);
return v___x_148_;
}
else
{
uint8_t v___x_149_; uint8_t v___x_150_; uint8_t v___x_151_; 
v___x_149_ = lean_byte_array_uget(v_a_142_, v___x_145_);
v___x_150_ = 0;
v___x_151_ = lean_uint8_dec_eq(v___x_149_, v___x_150_);
if (v___x_151_ == 0)
{
return v_n_143_;
}
else
{
v_n_143_ = v___x_145_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* fv_num_copy(lean_object* v_a_158_, size_t v_i_159_, size_t v_n_160_, size_t v_more_161_){
_start:
{
lean_object* v___x_162_; size_t v___x_163_; size_t v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; uint8_t v___x_169_; lean_object* v___x_170_; 
v___x_162_ = lean_usize_to_nat(v_i_159_);
v___x_163_ = lean_usize_sub(v_n_160_, v_i_159_);
v___x_164_ = lean_usize_add(v___x_163_, v_more_161_);
v___x_165_ = lean_usize_to_nat(v___x_164_);
v___x_166_ = lean_mk_empty_byte_array(v___x_165_);
lean_dec(v___x_165_);
v___x_167_ = lean_unsigned_to_nat(0u);
v___x_168_ = lean_usize_to_nat(v___x_163_);
v___x_169_ = 1;
v___x_170_ = lean_byte_array_copy_slice(v_a_158_, v___x_162_, v___x_166_, v___x_167_, v___x_168_, v___x_169_);
return v___x_170_;
}
}
LEAN_EXPORT lean_object* fv_num_trim(lean_object* v_a_179_){
_start:
{
size_t v___x_180_; size_t v_n_181_; uint8_t v___x_182_; 
v___x_180_ = lean_sarray_size(v_a_179_);
v_n_181_ = fv_num_lengthFrom(v_a_179_, v___x_180_);
v___x_182_ = lean_usize_dec_eq(v_n_181_, v___x_180_);
if (v___x_182_ == 0)
{
size_t v___x_183_; lean_object* v___x_184_; 
v___x_183_ = ((size_t)0ULL);
v___x_184_ = fv_num_copy(v_a_179_, v___x_183_, v_n_181_, v___x_183_);
return v___x_184_;
}
else
{
lean_inc_ref(v_a_179_);
return v_a_179_;
}
}
}
LEAN_EXPORT lean_object* fv_num_nothing(lean_object* v_a_187_){
_start:
{
size_t v___x_188_; lean_object* v___x_189_; 
v___x_188_ = ((size_t)0ULL);
v___x_189_ = fv_num_copy(v_a_187_, v___x_188_, v___x_188_, v___x_188_);
return v___x_189_;
}
}
LEAN_EXPORT uint8_t fv_num_compareFrom(lean_object* v_a_192_, lean_object* v_b_193_, size_t v_n_194_){
_start:
{
size_t v___x_195_; size_t v___x_196_; size_t v___x_197_; uint8_t v___x_198_; 
v___x_195_ = ((size_t)1ULL);
v___x_196_ = lean_usize_sub(v_n_194_, v___x_195_);
v___x_197_ = lean_sarray_size(v_a_192_);
v___x_198_ = lean_usize_dec_lt(v___x_196_, v___x_197_);
if (v___x_198_ == 0)
{
uint8_t v___x_199_; 
v___x_199_ = 1;
return v___x_199_;
}
else
{
size_t v___x_200_; uint8_t v___x_201_; 
v___x_200_ = lean_sarray_size(v_b_193_);
v___x_201_ = lean_usize_dec_lt(v___x_196_, v___x_200_);
if (v___x_201_ == 0)
{
uint8_t v___x_202_; 
v___x_202_ = 1;
return v___x_202_;
}
else
{
uint8_t v_x_203_; uint8_t v_y_204_; uint8_t v___x_205_; 
v_x_203_ = lean_byte_array_uget(v_a_192_, v___x_196_);
v_y_204_ = lean_byte_array_uget(v_b_193_, v___x_196_);
v___x_205_ = lean_uint8_dec_eq(v_x_203_, v_y_204_);
if (v___x_205_ == 0)
{
uint8_t v___x_206_; 
v___x_206_ = lean_uint8_dec_lt(v_x_203_, v_y_204_);
if (v___x_206_ == 0)
{
uint8_t v___x_207_; 
v___x_207_ = 2;
return v___x_207_;
}
else
{
uint8_t v___x_208_; 
v___x_208_ = 0;
return v___x_208_;
}
}
else
{
v_n_194_ = v___x_196_;
goto _start;
}
}
}
}
}
LEAN_EXPORT uint64_t fv_num_window(lean_object* v_a_216_, size_t v_low_217_, size_t v_i_218_, uint64_t v_acc_219_){
_start:
{
uint8_t v___x_220_; 
v___x_220_ = lean_usize_dec_lt(v_low_217_, v_i_218_);
if (v___x_220_ == 0)
{
return v_acc_219_;
}
else
{
size_t v___x_221_; size_t v___x_222_; size_t v___x_223_; uint8_t v___x_224_; 
v___x_221_ = ((size_t)1ULL);
v___x_222_ = lean_usize_sub(v_i_218_, v___x_221_);
v___x_223_ = lean_sarray_size(v_a_216_);
v___x_224_ = lean_usize_dec_lt(v___x_222_, v___x_223_);
if (v___x_224_ == 0)
{
return v_acc_219_;
}
else
{
uint64_t v___x_225_; uint64_t v___x_226_; uint8_t v___x_227_; uint64_t v___x_228_; uint64_t v___x_229_; 
v___x_225_ = 8ULL;
v___x_226_ = lean_uint64_shift_left(v_acc_219_, v___x_225_);
v___x_227_ = lean_byte_array_uget(v_a_216_, v___x_222_);
v___x_228_ = lean_uint8_to_uint64(v___x_227_);
v___x_229_ = lean_uint64_add(v___x_226_, v___x_228_);
v_i_218_ = v___x_222_;
v_acc_219_ = v___x_229_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* fv_num_divShort(lean_object* v_x_240_, uint64_t v_d_241_, size_t v_i_242_, uint64_t v_rest_243_){
_start:
{
size_t v___x_244_; size_t v___x_245_; size_t v___x_246_; uint8_t v___x_247_; 
v___x_244_ = ((size_t)1ULL);
v___x_245_ = lean_usize_sub(v_i_242_, v___x_244_);
v___x_246_ = lean_sarray_size(v_x_240_);
v___x_247_ = lean_usize_dec_lt(v___x_245_, v___x_246_);
if (v___x_247_ == 0)
{
lean_object* v___x_248_; 
v___x_248_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_248_, 0, v_x_240_);
lean_ctor_set_uint64(v___x_248_, sizeof(void*)*1, v_rest_243_);
return v___x_248_;
}
else
{
uint64_t v___x_249_; uint64_t v___x_250_; uint8_t v___x_251_; uint64_t v___x_252_; uint64_t v_t_253_; uint64_t v___x_254_; uint8_t v___x_255_; lean_object* v___x_256_; uint64_t v___x_257_; 
v___x_249_ = 8ULL;
v___x_250_ = lean_uint64_shift_left(v_rest_243_, v___x_249_);
v___x_251_ = lean_byte_array_uget(v_x_240_, v___x_245_);
v___x_252_ = lean_uint8_to_uint64(v___x_251_);
v_t_253_ = lean_uint64_add(v___x_250_, v___x_252_);
v___x_254_ = lean_uint64_div(v_t_253_, v_d_241_);
v___x_255_ = lean_uint64_to_uint8(v___x_254_);
v___x_256_ = lean_byte_array_uset(v_x_240_, v___x_245_, v___x_255_);
v___x_257_ = lean_uint64_mod(v_t_253_, v_d_241_);
v_x_240_ = v___x_256_;
v_i_242_ = v___x_245_;
v_rest_243_ = v___x_257_;
goto _start;
}
}
}
LEAN_EXPORT uint8_t fv_num_smaller(lean_object* v_x_267_, lean_object* v_b_268_, size_t v_n_269_){
_start:
{
size_t v___x_270_; uint8_t v___x_271_; 
v___x_270_ = lean_sarray_size(v_b_268_);
v___x_271_ = lean_usize_dec_lt(v_n_269_, v___x_270_);
if (v___x_271_ == 0)
{
uint8_t v___x_272_; 
v___x_272_ = lean_usize_dec_lt(v___x_270_, v_n_269_);
if (v___x_272_ == 0)
{
uint8_t v___x_273_; 
v___x_273_ = fv_num_compareFrom(v_x_267_, v_b_268_, v_n_269_);
if (v___x_273_ == 0)
{
uint8_t v___x_274_; 
v___x_274_ = 1;
return v___x_274_;
}
else
{
return v___x_272_;
}
}
else
{
return v___x_271_;
}
}
else
{
return v___x_271_;
}
}
}
LEAN_EXPORT size_t fv_num_start(size_t v_n_281_, size_t v_low_282_){
_start:
{
size_t v___x_283_; size_t v___x_284_; uint8_t v___x_285_; 
v___x_283_ = lean_usize_sub(v_n_281_, v_low_282_);
v___x_284_ = ((size_t)8ULL);
v___x_285_ = lean_usize_dec_lt(v___x_283_, v___x_284_);
if (v___x_285_ == 0)
{
size_t v___x_286_; 
v___x_286_ = lean_usize_sub(v_n_281_, v___x_284_);
return v___x_286_;
}
else
{
return v_low_282_;
}
}
}
LEAN_EXPORT uint64_t fv_num_guess(lean_object* v_x_293_, lean_object* v_b_294_, uint64_t v_top_295_, size_t v_n_296_){
_start:
{
size_t v___x_297_; size_t v___x_298_; size_t v___x_299_; size_t v___x_300_; uint64_t v___x_301_; uint64_t v___x_302_; uint64_t v___x_303_; 
v___x_297_ = lean_sarray_size(v_b_294_);
v___x_298_ = ((size_t)5ULL);
v___x_299_ = lean_usize_sub(v___x_297_, v___x_298_);
v___x_300_ = fv_num_start(v_n_296_, v___x_299_);
v___x_301_ = 0ULL;
v___x_302_ = fv_num_window(v_x_293_, v___x_300_, v_n_296_, v___x_301_);
v___x_303_ = lean_uint64_div(v___x_302_, v_top_295_);
return v___x_303_;
}
}
LEAN_EXPORT lean_object* fv_num_divLong___redArg(lean_object* v_x_312_, lean_object* v_q_313_, lean_object* v_b_314_, uint64_t v_top_315_, size_t v_n_316_){
_start:
{
size_t v_m_317_; uint8_t v___x_318_; 
v_m_317_ = fv_num_lengthFrom(v_x_312_, v_n_316_);
v___x_318_ = fv_num_smaller(v_x_312_, v_b_314_, v_m_317_);
if (v___x_318_ == 0)
{
uint64_t v_g_319_; uint64_t v___x_320_; uint8_t v___x_321_; 
v_g_319_ = fv_num_guess(v_x_312_, v_b_314_, v_top_315_, v_m_317_);
v___x_320_ = 0ULL;
v___x_321_ = lean_uint64_dec_eq(v_g_319_, v___x_320_);
if (v___x_321_ == 0)
{
size_t v___x_322_; size_t v___x_323_; size_t v___x_324_; size_t v___x_325_; size_t v_j_326_; size_t v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; 
v___x_322_ = lean_sarray_size(v_b_314_);
v___x_323_ = ((size_t)5ULL);
v___x_324_ = lean_usize_sub(v___x_322_, v___x_323_);
v___x_325_ = fv_num_start(v_m_317_, v___x_324_);
v_j_326_ = lean_usize_sub(v___x_325_, v___x_324_);
v___x_327_ = ((size_t)0ULL);
v___x_328_ = fv_num_subMul(v_x_312_, v_b_314_, v_g_319_, v___x_327_, v_j_326_, v___x_320_);
v___x_329_ = fv_num_carryAt(v_q_313_, v_j_326_, v_g_319_);
v_x_312_ = v___x_328_;
v_q_313_ = v___x_329_;
v_n_316_ = v_m_317_;
goto _start;
}
else
{
uint64_t v___x_331_; size_t v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; 
v___x_331_ = 1ULL;
v___x_332_ = ((size_t)0ULL);
v___x_333_ = fv_num_subMul(v_x_312_, v_b_314_, v___x_331_, v___x_332_, v___x_332_, v___x_320_);
v___x_334_ = fv_num_carryAt(v_q_313_, v___x_332_, v___x_331_);
v_x_312_ = v___x_333_;
v_q_313_ = v___x_334_;
v_n_316_ = v_m_317_;
goto _start;
}
}
else
{
lean_object* v___x_336_; size_t v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; 
v___x_336_ = fv_num_trim(v_q_313_);
lean_dec_ref(v_q_313_);
v___x_337_ = ((size_t)0ULL);
v___x_338_ = fv_num_copy(v_x_312_, v___x_337_, v_m_317_, v___x_337_);
lean_dec_ref(v_x_312_);
v___x_339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_339_, 0, v___x_336_);
lean_ctor_set(v___x_339_, 1, v___x_338_);
return v___x_339_;
}
}
}
LEAN_EXPORT lean_object* fv_num_pad(lean_object* v_out_364_, size_t v_m_365_){
_start:
{
size_t v___x_366_; uint8_t v___x_367_; 
v___x_366_ = ((size_t)0ULL);
v___x_367_ = lean_usize_dec_eq(v_m_365_, v___x_366_);
if (v___x_367_ == 0)
{
uint8_t v___x_368_; lean_object* v___x_369_; size_t v___x_370_; size_t v___x_371_; 
v___x_368_ = 0;
v___x_369_ = lean_byte_array_push(v_out_364_, v___x_368_);
v___x_370_ = ((size_t)1ULL);
v___x_371_ = lean_usize_sub(v_m_365_, v___x_370_);
v_out_364_ = v___x_369_;
v_m_365_ = v___x_371_;
goto _start;
}
else
{
return v_out_364_;
}
}
}
LEAN_EXPORT lean_object* fv_num_of(size_t v_room_377_, uint64_t v_n_378_){
_start:
{
lean_object* v___x_379_; lean_object* v___x_380_; size_t v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; 
v___x_379_ = lean_usize_to_nat(v_room_377_);
v___x_380_ = lean_mk_empty_byte_array(v___x_379_);
lean_dec(v___x_379_);
v___x_381_ = ((size_t)0ULL);
v___x_382_ = fv_num_carryAt(v___x_380_, v___x_381_, v_n_378_);
v___x_383_ = fv_num_trim(v___x_382_);
lean_dec_ref(v___x_382_);
return v___x_383_;
}
}
LEAN_EXPORT uint64_t fv_num_low(lean_object* v_a_389_){
_start:
{
size_t v___x_390_; size_t v___y_392_; size_t v___x_395_; size_t v___x_396_; uint8_t v___x_397_; 
v___x_390_ = ((size_t)0ULL);
v___x_395_ = lean_sarray_size(v_a_389_);
v___x_396_ = ((size_t)8ULL);
v___x_397_ = lean_usize_dec_lt(v___x_395_, v___x_396_);
if (v___x_397_ == 0)
{
v___y_392_ = v___x_396_;
goto v___jp_391_;
}
else
{
v___y_392_ = v___x_395_;
goto v___jp_391_;
}
v___jp_391_:
{
uint64_t v___x_393_; uint64_t v___x_394_; 
v___x_393_ = 0ULL;
v___x_394_ = fv_num_window(v_a_389_, v___x_390_, v___y_392_, v___x_393_);
return v___x_394_;
}
}
}
LEAN_EXPORT uint8_t fv_num_compare(lean_object* v_a_401_, lean_object* v_b_402_){
_start:
{
size_t v___x_403_; size_t v___x_404_; uint8_t v___x_405_; 
v___x_403_ = lean_sarray_size(v_a_401_);
v___x_404_ = lean_sarray_size(v_b_402_);
v___x_405_ = lean_usize_dec_lt(v___x_403_, v___x_404_);
if (v___x_405_ == 0)
{
uint8_t v___x_406_; 
v___x_406_ = lean_usize_dec_lt(v___x_404_, v___x_403_);
if (v___x_406_ == 0)
{
uint8_t v___x_407_; 
v___x_407_ = fv_num_compareFrom(v_a_401_, v_b_402_, v___x_403_);
return v___x_407_;
}
else
{
uint8_t v___x_408_; 
v___x_408_ = 2;
return v___x_408_;
}
}
else
{
uint8_t v___x_409_; 
v___x_409_ = 0;
return v___x_409_;
}
}
}
LEAN_EXPORT lean_object* fv_num_add(lean_object* v_a_414_, lean_object* v_b_415_){
_start:
{
size_t v___x_416_; size_t v___x_417_; uint8_t v___x_418_; 
v___x_416_ = lean_sarray_size(v_a_414_);
v___x_417_ = lean_sarray_size(v_b_415_);
v___x_418_ = lean_usize_dec_lt(v___x_416_, v___x_417_);
if (v___x_418_ == 0)
{
size_t v___x_419_; size_t v___x_420_; lean_object* v___x_421_; uint64_t v___x_422_; uint64_t v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; 
v___x_419_ = ((size_t)0ULL);
v___x_420_ = ((size_t)1ULL);
v___x_421_ = fv_num_copy(v_a_414_, v___x_419_, v___x_416_, v___x_420_);
v___x_422_ = 1ULL;
v___x_423_ = 0ULL;
v___x_424_ = fv_num_addMul(v___x_421_, v_b_415_, v___x_422_, v___x_419_, v___x_419_, v___x_423_);
v___x_425_ = fv_num_trim(v___x_424_);
lean_dec_ref(v___x_424_);
return v___x_425_;
}
else
{
size_t v___x_426_; size_t v___x_427_; lean_object* v___x_428_; uint64_t v___x_429_; uint64_t v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; 
v___x_426_ = ((size_t)0ULL);
v___x_427_ = ((size_t)1ULL);
v___x_428_ = fv_num_copy(v_b_415_, v___x_426_, v___x_417_, v___x_427_);
v___x_429_ = 1ULL;
v___x_430_ = 0ULL;
v___x_431_ = fv_num_addMul(v___x_428_, v_a_414_, v___x_429_, v___x_426_, v___x_426_, v___x_430_);
v___x_432_ = fv_num_trim(v___x_431_);
lean_dec_ref(v___x_431_);
return v___x_432_;
}
}
}
LEAN_EXPORT lean_object* fv_num_sub(lean_object* v_a_436_, lean_object* v_b_437_){
_start:
{
uint8_t v___x_438_; 
v___x_438_ = fv_num_compare(v_a_436_, v_b_437_);
if (v___x_438_ == 0)
{
lean_object* v___x_439_; 
v___x_439_ = fv_num_nothing(v_a_436_);
return v___x_439_;
}
else
{
size_t v___x_440_; size_t v___x_441_; lean_object* v___x_442_; uint64_t v___x_443_; uint64_t v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; 
v___x_440_ = ((size_t)0ULL);
v___x_441_ = lean_sarray_size(v_a_436_);
v___x_442_ = fv_num_copy(v_a_436_, v___x_440_, v___x_441_, v___x_440_);
v___x_443_ = 1ULL;
v___x_444_ = 0ULL;
v___x_445_ = fv_num_subMul(v___x_442_, v_b_437_, v___x_443_, v___x_440_, v___x_440_, v___x_444_);
v___x_446_ = fv_num_trim(v___x_445_);
lean_dec_ref(v___x_445_);
return v___x_446_;
}
}
}
LEAN_EXPORT size_t fv_num_six(lean_object* v_b_450_, size_t v_j_451_){
_start:
{
size_t v___x_452_; size_t v___x_453_; size_t v___x_454_; uint8_t v___x_455_; 
v___x_452_ = lean_sarray_size(v_b_450_);
v___x_453_ = lean_usize_sub(v___x_452_, v_j_451_);
v___x_454_ = ((size_t)6ULL);
v___x_455_ = lean_usize_dec_lt(v___x_453_, v___x_454_);
if (v___x_455_ == 0)
{
size_t v___x_456_; 
v___x_456_ = lean_usize_add(v_j_451_, v___x_454_);
return v___x_456_;
}
else
{
return v___x_452_;
}
}
}
LEAN_EXPORT lean_object* fv_num_mulFrom(lean_object* v_out_462_, lean_object* v_a_463_, lean_object* v_b_464_, size_t v_j_465_){
_start:
{
size_t v___x_466_; uint8_t v___x_467_; 
v___x_466_ = lean_sarray_size(v_b_464_);
v___x_467_ = lean_usize_dec_lt(v_j_465_, v___x_466_);
if (v___x_467_ == 0)
{
return v_out_462_;
}
else
{
size_t v___x_468_; uint64_t v___x_469_; uint64_t v___x_470_; size_t v___x_471_; lean_object* v___x_472_; 
v___x_468_ = fv_num_six(v_b_464_, v_j_465_);
v___x_469_ = 0ULL;
v___x_470_ = fv_num_window(v_b_464_, v_j_465_, v___x_468_, v___x_469_);
v___x_471_ = ((size_t)0ULL);
v___x_472_ = fv_num_addMul(v_out_462_, v_a_463_, v___x_470_, v___x_471_, v_j_465_, v___x_469_);
v_out_462_ = v___x_472_;
v_j_465_ = v___x_468_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* fv_num_mul(lean_object* v_a_480_, lean_object* v_b_481_){
_start:
{
size_t v___x_482_; size_t v___x_483_; size_t v___x_484_; size_t v___x_485_; lean_object* v_out_486_; uint8_t v___x_487_; 
v___x_482_ = ((size_t)0ULL);
v___x_483_ = lean_sarray_size(v_a_480_);
v___x_484_ = lean_sarray_size(v_b_481_);
v___x_485_ = lean_usize_add(v___x_483_, v___x_484_);
v_out_486_ = fv_num_copy(v_a_480_, v___x_482_, v___x_482_, v___x_485_);
v___x_487_ = lean_usize_dec_lt(v___x_483_, v___x_484_);
if (v___x_487_ == 0)
{
lean_object* v___x_488_; lean_object* v___x_489_; 
v___x_488_ = fv_num_mulFrom(v_out_486_, v_a_480_, v_b_481_, v___x_482_);
v___x_489_ = fv_num_trim(v___x_488_);
lean_dec_ref(v___x_488_);
return v___x_489_;
}
else
{
lean_object* v___x_490_; lean_object* v___x_491_; 
v___x_490_ = fv_num_mulFrom(v_out_486_, v_b_481_, v_a_480_, v___x_482_);
v___x_491_ = fv_num_trim(v___x_490_);
lean_dec_ref(v___x_490_);
return v___x_491_;
}
}
}
LEAN_EXPORT lean_object* fv_num_divide(lean_object* v_a_495_, lean_object* v_b_496_){
_start:
{
size_t v_n_497_; size_t v_m_498_; size_t v___x_499_; uint8_t v___x_504_; 
v_n_497_ = lean_sarray_size(v_a_495_);
v_m_498_ = lean_sarray_size(v_b_496_);
v___x_499_ = ((size_t)0ULL);
v___x_504_ = lean_usize_dec_eq(v_m_498_, v___x_499_);
if (v___x_504_ == 0)
{
uint8_t v___x_505_; 
v___x_505_ = lean_usize_dec_lt(v_n_497_, v_m_498_);
if (v___x_505_ == 0)
{
size_t v___x_506_; uint8_t v___x_507_; 
v___x_506_ = ((size_t)8ULL);
v___x_507_ = lean_usize_dec_lt(v_m_498_, v___x_506_);
if (v___x_507_ == 0)
{
lean_object* v___x_508_; lean_object* v___x_509_; size_t v___x_510_; size_t v___x_511_; size_t v___x_512_; lean_object* v___x_513_; size_t v___x_514_; size_t v___x_515_; uint64_t v___x_516_; uint64_t v___x_517_; uint64_t v___x_518_; uint64_t v___x_519_; lean_object* v___x_520_; 
v___x_508_ = fv_num_copy(v_a_495_, v___x_499_, v_n_497_, v___x_499_);
v___x_509_ = fv_num_nothing(v_a_495_);
v___x_510_ = lean_usize_sub(v_n_497_, v_m_498_);
v___x_511_ = ((size_t)1ULL);
v___x_512_ = lean_usize_add(v___x_510_, v___x_511_);
v___x_513_ = fv_num_pad(v___x_509_, v___x_512_);
v___x_514_ = ((size_t)5ULL);
v___x_515_ = lean_usize_sub(v_m_498_, v___x_514_);
v___x_516_ = 0ULL;
v___x_517_ = fv_num_window(v_b_496_, v___x_515_, v_m_498_, v___x_516_);
v___x_518_ = 1ULL;
v___x_519_ = lean_uint64_add(v___x_517_, v___x_518_);
v___x_520_ = fv_num_divLong___redArg(v___x_508_, v___x_513_, v_b_496_, v___x_519_, v_n_497_);
return v___x_520_;
}
else
{
lean_object* v___x_521_; uint64_t v___x_522_; uint64_t v___x_523_; lean_object* v_r_524_; lean_object* v_digits_525_; uint64_t v_rest_526_; lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; 
v___x_521_ = fv_num_copy(v_a_495_, v___x_499_, v_n_497_, v___x_499_);
v___x_522_ = 0ULL;
v___x_523_ = fv_num_window(v_b_496_, v___x_499_, v_m_498_, v___x_522_);
v_r_524_ = fv_num_divShort(v___x_521_, v___x_523_, v_n_497_, v___x_522_);
v_digits_525_ = lean_ctor_get(v_r_524_, 0);
lean_inc_ref(v_digits_525_);
v_rest_526_ = lean_ctor_get_uint64(v_r_524_, sizeof(void*)*1);
lean_dec_ref(v_r_524_);
v___x_527_ = fv_num_trim(v_digits_525_);
lean_dec_ref(v_digits_525_);
v___x_528_ = fv_num_of(v_m_498_, v_rest_526_);
v___x_529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_529_, 0, v___x_527_);
lean_ctor_set(v___x_529_, 1, v___x_528_);
return v___x_529_;
}
}
else
{
goto v___jp_500_;
}
}
else
{
goto v___jp_500_;
}
v___jp_500_:
{
lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; 
v___x_501_ = fv_num_nothing(v_a_495_);
v___x_502_ = fv_num_copy(v_a_495_, v___x_499_, v_n_497_, v___x_499_);
v___x_503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_503_, 0, v___x_501_);
lean_ctor_set(v___x_503_, 1, v___x_502_);
return v___x_503_;
}
}
}
LEAN_EXPORT lean_object* fv_num_up(lean_object* v_a_533_, uint64_t v_s_534_){
_start:
{
uint64_t v___x_535_; uint64_t v___x_536_; size_t v_w_537_; lean_object* v___x_538_; lean_object* v___x_539_; uint64_t v___x_540_; uint64_t v___x_541_; uint64_t v___x_542_; uint64_t v___x_543_; size_t v___x_544_; uint64_t v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; 
v___x_535_ = 3ULL;
v___x_536_ = lean_uint64_shift_right(v_s_534_, v___x_535_);
v_w_537_ = lean_uint64_to_usize(v___x_536_);
v___x_538_ = fv_num_nothing(v_a_533_);
v___x_539_ = fv_num_pad(v___x_538_, v_w_537_);
v___x_540_ = 1ULL;
v___x_541_ = 7ULL;
v___x_542_ = lean_uint64_land(v_s_534_, v___x_541_);
v___x_543_ = lean_uint64_shift_left(v___x_540_, v___x_542_);
v___x_544_ = ((size_t)0ULL);
v___x_545_ = 0ULL;
v___x_546_ = fv_num_addMul(v___x_539_, v_a_533_, v___x_543_, v___x_544_, v_w_537_, v___x_545_);
v___x_547_ = fv_num_trim(v___x_546_);
lean_dec_ref(v___x_546_);
return v___x_547_;
}
}
LEAN_EXPORT lean_object* fv_num_downFrom(lean_object* v_x_552_, uint64_t v_s_553_, uint64_t v_d_554_, size_t v_i_555_, uint64_t v_rest_556_){
_start:
{
size_t v___x_557_; size_t v___x_558_; size_t v___x_559_; uint8_t v___x_560_; 
v___x_557_ = ((size_t)1ULL);
v___x_558_ = lean_usize_sub(v_i_555_, v___x_557_);
v___x_559_ = lean_sarray_size(v_x_552_);
v___x_560_ = lean_usize_dec_lt(v___x_558_, v___x_559_);
if (v___x_560_ == 0)
{
return v_x_552_;
}
else
{
uint64_t v___x_561_; uint64_t v___x_562_; uint8_t v___x_563_; uint64_t v___x_564_; uint64_t v_t_565_; uint64_t v___x_566_; uint8_t v___x_567_; lean_object* v___x_568_; uint64_t v___x_569_; uint64_t v___x_570_; uint64_t v___x_571_; 
v___x_561_ = 8ULL;
v___x_562_ = lean_uint64_shift_left(v_rest_556_, v___x_561_);
v___x_563_ = lean_byte_array_uget(v_x_552_, v___x_558_);
v___x_564_ = lean_uint8_to_uint64(v___x_563_);
v_t_565_ = lean_uint64_add(v___x_562_, v___x_564_);
v___x_566_ = lean_uint64_shift_right(v_t_565_, v_s_553_);
v___x_567_ = lean_uint64_to_uint8(v___x_566_);
v___x_568_ = lean_byte_array_uset(v_x_552_, v___x_558_, v___x_567_);
v___x_569_ = 1ULL;
v___x_570_ = lean_uint64_sub(v_d_554_, v___x_569_);
v___x_571_ = lean_uint64_land(v_t_565_, v___x_570_);
v_x_552_ = v___x_568_;
v_i_555_ = v___x_558_;
v_rest_556_ = v___x_571_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* fv_num_down(lean_object* v_a_583_, lean_object* v_t_584_){
_start:
{
size_t v___x_585_; size_t v___x_586_; uint8_t v___x_587_; 
v___x_585_ = ((size_t)8ULL);
v___x_586_ = lean_sarray_size(v_t_584_);
v___x_587_ = lean_usize_dec_lt(v___x_585_, v___x_586_);
if (v___x_587_ == 0)
{
size_t v_n_588_; size_t v___x_589_; uint64_t v___x_590_; uint64_t v_s_591_; uint64_t v___x_592_; uint64_t v_w_593_; uint64_t v___x_594_; uint8_t v___x_595_; 
v_n_588_ = lean_sarray_size(v_a_583_);
v___x_589_ = ((size_t)0ULL);
v___x_590_ = 0ULL;
v_s_591_ = fv_num_window(v_t_584_, v___x_589_, v___x_586_, v___x_590_);
v___x_592_ = 3ULL;
v_w_593_ = lean_uint64_shift_right(v_s_591_, v___x_592_);
v___x_594_ = lean_usize_to_uint64(v_n_588_);
v___x_595_ = lean_uint64_dec_lt(v_w_593_, v___x_594_);
if (v___x_595_ == 0)
{
lean_object* v___x_596_; 
v___x_596_ = fv_num_nothing(v_a_583_);
return v___x_596_;
}
else
{
size_t v_w_597_; lean_object* v___x_598_; uint64_t v___x_599_; uint64_t v___x_600_; uint64_t v___x_601_; uint64_t v___x_602_; size_t v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; 
v_w_597_ = lean_uint64_to_usize(v_w_593_);
v___x_598_ = fv_num_copy(v_a_583_, v_w_597_, v_n_588_, v___x_589_);
v___x_599_ = 7ULL;
v___x_600_ = lean_uint64_land(v_s_591_, v___x_599_);
v___x_601_ = 1ULL;
v___x_602_ = lean_uint64_shift_left(v___x_601_, v___x_600_);
v___x_603_ = lean_usize_sub(v_n_588_, v_w_597_);
v___x_604_ = fv_num_downFrom(v___x_598_, v___x_600_, v___x_602_, v___x_603_, v___x_590_);
v___x_605_ = fv_num_trim(v___x_604_);
lean_dec_ref(v___x_604_);
return v___x_605_;
}
}
else
{
lean_object* v___x_606_; 
v___x_606_ = fv_num_nothing(v_a_583_);
return v___x_606_;
}
}
}
LEAN_EXPORT lean_object* fv_num_bitsFrom(lean_object* v_out_610_, lean_object* v_b_611_, uint8_t v_both_612_, uint8_t v_one_613_, size_t v_k_614_){
_start:
{
size_t v___x_615_; uint8_t v___x_616_; 
v___x_615_ = lean_sarray_size(v_out_610_);
v___x_616_ = lean_usize_dec_lt(v_k_614_, v___x_615_);
if (v___x_616_ == 0)
{
return v_out_610_;
}
else
{
uint8_t v_x_617_; uint8_t v___y_619_; size_t v___x_629_; uint8_t v___x_630_; 
v_x_617_ = lean_byte_array_uget(v_out_610_, v_k_614_);
v___x_629_ = lean_sarray_size(v_b_611_);
v___x_630_ = lean_usize_dec_lt(v_k_614_, v___x_629_);
if (v___x_630_ == 0)
{
uint8_t v___x_631_; 
v___x_631_ = 0;
v___y_619_ = v___x_631_;
goto v___jp_618_;
}
else
{
uint8_t v___x_632_; 
v___x_632_ = lean_byte_array_uget(v_b_611_, v_k_614_);
v___y_619_ = v___x_632_;
goto v___jp_618_;
}
v___jp_618_:
{
uint8_t v___x_620_; uint8_t v___x_621_; uint8_t v___x_622_; uint8_t v___x_623_; uint8_t v___x_624_; lean_object* v___x_625_; size_t v___x_626_; size_t v___x_627_; 
v___x_620_ = lean_uint8_land(v_x_617_, v___y_619_);
v___x_621_ = lean_uint8_land(v___x_620_, v_both_612_);
v___x_622_ = lean_uint8_xor(v_x_617_, v___y_619_);
v___x_623_ = lean_uint8_land(v___x_622_, v_one_613_);
v___x_624_ = lean_uint8_lor(v___x_621_, v___x_623_);
v___x_625_ = lean_byte_array_uset(v_out_610_, v_k_614_, v___x_624_);
v___x_626_ = ((size_t)1ULL);
v___x_627_ = lean_usize_add(v_k_614_, v___x_626_);
v_out_610_ = v___x_625_;
v_k_614_ = v___x_627_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* fv_num_bits(lean_object* v_a_642_, lean_object* v_b_643_, uint8_t v_both_644_, uint8_t v_one_645_){
_start:
{
size_t v___x_646_; size_t v___x_647_; uint8_t v___x_648_; 
v___x_646_ = lean_sarray_size(v_a_642_);
v___x_647_ = lean_sarray_size(v_b_643_);
v___x_648_ = lean_usize_dec_lt(v___x_646_, v___x_647_);
if (v___x_648_ == 0)
{
size_t v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; 
v___x_649_ = ((size_t)0ULL);
v___x_650_ = fv_num_copy(v_a_642_, v___x_649_, v___x_646_, v___x_649_);
v___x_651_ = fv_num_bitsFrom(v___x_650_, v_b_643_, v_both_644_, v_one_645_, v___x_649_);
v___x_652_ = fv_num_trim(v___x_651_);
lean_dec_ref(v___x_651_);
return v___x_652_;
}
else
{
size_t v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; 
v___x_653_ = ((size_t)0ULL);
v___x_654_ = fv_num_copy(v_b_643_, v___x_653_, v___x_647_, v___x_653_);
v___x_655_ = fv_num_bitsFrom(v___x_654_, v_a_642_, v_both_644_, v_one_645_, v___x_653_);
v___x_656_ = fv_num_trim(v___x_655_);
lean_dec_ref(v___x_655_);
return v___x_656_;
}
}
}
LEAN_EXPORT lean_object* fv_num_land(lean_object* v_a_664_, lean_object* v_b_665_){
_start:
{
uint8_t v___x_666_; uint8_t v___x_667_; lean_object* v___x_668_; 
v___x_666_ = 255;
v___x_667_ = 0;
v___x_668_ = fv_num_bits(v_a_664_, v_b_665_, v___x_666_, v___x_667_);
return v___x_668_;
}
}
LEAN_EXPORT lean_object* fv_num_lor(lean_object* v_a_672_, lean_object* v_b_673_){
_start:
{
uint8_t v___x_674_; lean_object* v___x_675_; 
v___x_674_ = 255;
v___x_675_ = fv_num_bits(v_a_672_, v_b_673_, v___x_674_, v___x_674_);
return v___x_675_;
}
}
LEAN_EXPORT lean_object* fv_num_xor(lean_object* v_a_679_, lean_object* v_b_680_){
_start:
{
uint8_t v___x_681_; uint8_t v___x_682_; lean_object* v___x_683_; 
v___x_681_ = 0;
v___x_682_ = 255;
v___x_683_ = fv_num_bits(v_a_679_, v_b_680_, v___x_681_, v___x_682_);
return v___x_683_;
}
}
LEAN_EXPORT uint64_t fv_num_log2(lean_object* v_a_687_){
_start:
{
size_t v_n_688_; size_t v___x_689_; size_t v___x_690_; uint8_t v___x_691_; 
v_n_688_ = lean_sarray_size(v_a_687_);
v___x_689_ = ((size_t)1ULL);
v___x_690_ = lean_usize_sub(v_n_688_, v___x_689_);
v___x_691_ = lean_usize_dec_lt(v___x_690_, v_n_688_);
if (v___x_691_ == 0)
{
uint64_t v___x_692_; 
v___x_692_ = 0ULL;
return v___x_692_;
}
else
{
uint64_t v___x_693_; uint64_t v___x_694_; uint64_t v___x_695_; uint8_t v___x_696_; uint8_t v___x_697_; uint64_t v___x_698_; uint64_t v___x_699_; 
v___x_693_ = lean_usize_to_uint64(v___x_690_);
v___x_694_ = 3ULL;
v___x_695_ = lean_uint64_shift_left(v___x_693_, v___x_694_);
v___x_696_ = lean_byte_array_uget(v_a_687_, v___x_690_);
v___x_697_ = lean_uint8_log2(v___x_696_);
v___x_698_ = lean_uint8_to_uint64(v___x_697_);
v___x_699_ = lean_uint64_add(v___x_695_, v___x_698_);
return v___x_699_;
}
}
}
LEAN_EXPORT uint64_t fv_num_zerosFrom(lean_object* v_a_703_, size_t v_i_704_){
_start:
{
size_t v___x_705_; uint8_t v___x_706_; 
v___x_705_ = lean_sarray_size(v_a_703_);
v___x_706_ = lean_usize_dec_lt(v_i_704_, v___x_705_);
if (v___x_706_ == 0)
{
uint64_t v___x_707_; 
v___x_707_ = 0ULL;
return v___x_707_;
}
else
{
uint8_t v_x_708_; uint8_t v___x_709_; uint8_t v___x_710_; 
v_x_708_ = lean_byte_array_uget(v_a_703_, v_i_704_);
v___x_709_ = 0;
v___x_710_ = lean_uint8_dec_eq(v_x_708_, v___x_709_);
if (v___x_710_ == 0)
{
uint64_t v___x_711_; uint64_t v___x_712_; uint64_t v___x_713_; uint8_t v___x_714_; uint8_t v___x_715_; uint8_t v___x_716_; uint64_t v___x_717_; uint64_t v___x_718_; 
v___x_711_ = lean_usize_to_uint64(v_i_704_);
v___x_712_ = 3ULL;
v___x_713_ = lean_uint64_shift_left(v___x_711_, v___x_712_);
v___x_714_ = lean_uint8_sub(v___x_709_, v_x_708_);
v___x_715_ = lean_uint8_land(v_x_708_, v___x_714_);
v___x_716_ = lean_uint8_log2(v___x_715_);
v___x_717_ = lean_uint8_to_uint64(v___x_716_);
v___x_718_ = lean_uint64_add(v___x_713_, v___x_717_);
return v___x_718_;
}
else
{
size_t v___x_719_; size_t v___x_720_; 
v___x_719_ = ((size_t)1ULL);
v___x_720_ = lean_usize_add(v_i_704_, v___x_719_);
v_i_704_ = v___x_720_;
goto _start;
}
}
}
}
LEAN_EXPORT uint64_t fv_num_trailing(lean_object* v_a_727_){
_start:
{
size_t v___x_728_; uint64_t v___x_729_; 
v___x_728_ = ((size_t)0ULL);
v___x_729_ = fv_num_zerosFrom(v_a_727_, v___x_728_);
return v___x_729_;
}
}
LEAN_EXPORT lean_object* fv_num_powerByte(lean_object* v_a_733_, lean_object* v_m_734_, uint8_t v_byte_735_, uint8_t v_j_736_, lean_object* v_acc_737_){
_start:
{
uint8_t v___x_738_; uint8_t v___x_739_; 
v___x_738_ = 0;
v___x_739_ = lean_uint8_dec_eq(v_j_736_, v___x_738_);
if (v___x_739_ == 0)
{
lean_object* v___x_740_; lean_object* v_acc_741_; uint8_t v___x_742_; uint8_t v___x_743_; uint8_t v___x_744_; uint8_t v___x_745_; uint8_t v___x_746_; 
v___x_740_ = lean_nat_mul(v_acc_737_, v_acc_737_);
lean_dec(v_acc_737_);
v_acc_741_ = lean_nat_mod(v___x_740_, v_m_734_);
lean_dec(v___x_740_);
v___x_742_ = 1;
v___x_743_ = lean_uint8_sub(v_j_736_, v___x_742_);
v___x_744_ = lean_uint8_shift_right(v_byte_735_, v___x_743_);
v___x_745_ = lean_uint8_land(v___x_744_, v___x_742_);
v___x_746_ = lean_uint8_dec_eq(v___x_745_, v___x_738_);
if (v___x_746_ == 0)
{
lean_object* v___x_747_; lean_object* v___x_748_; 
v___x_747_ = lean_nat_mul(v_acc_741_, v_a_733_);
lean_dec(v_acc_741_);
v___x_748_ = lean_nat_mod(v___x_747_, v_m_734_);
lean_dec(v___x_747_);
v_j_736_ = v___x_743_;
v_acc_737_ = v___x_748_;
goto _start;
}
else
{
v_j_736_ = v___x_743_;
v_acc_737_ = v_acc_741_;
goto _start;
}
}
else
{
return v_acc_737_;
}
}
}
LEAN_EXPORT lean_object* fv_num_powerFrom(lean_object* v_a_759_, lean_object* v_m_760_, lean_object* v_e_761_, size_t v_i_762_, lean_object* v_acc_763_){
_start:
{
size_t v___x_764_; size_t v___x_765_; size_t v___x_766_; uint8_t v___x_767_; 
v___x_764_ = ((size_t)1ULL);
v___x_765_ = lean_usize_sub(v_i_762_, v___x_764_);
v___x_766_ = lean_sarray_size(v_e_761_);
v___x_767_ = lean_usize_dec_lt(v___x_765_, v___x_766_);
if (v___x_767_ == 0)
{
return v_acc_763_;
}
else
{
uint8_t v___x_768_; uint8_t v___x_769_; lean_object* v___x_770_; 
v___x_768_ = lean_byte_array_uget(v_e_761_, v___x_765_);
v___x_769_ = 8;
v___x_770_ = fv_num_powerByte(v_a_759_, v_m_760_, v___x_768_, v___x_769_, v_acc_763_);
v_i_762_ = v___x_765_;
v_acc_763_ = v___x_770_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* fv_num_power(lean_object* v_a_779_, lean_object* v_e_780_, lean_object* v_m_781_){
_start:
{
size_t v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; 
v___x_782_ = lean_sarray_size(v_e_780_);
v___x_783_ = lean_unsigned_to_nat(1u);
v___x_784_ = lean_nat_mod(v___x_783_, v_m_781_);
v___x_785_ = fv_num_powerFrom(v_a_779_, v_m_781_, v_e_780_, v___x_782_, v___x_784_);
return v___x_785_;
}
}
LEAN_EXPORT lean_object* fv_num_gcd(lean_object* v_a_790_, lean_object* v_b_791_){
_start:
{
lean_object* v___x_792_; uint8_t v___x_793_; 
v___x_792_ = lean_unsigned_to_nat(0u);
v___x_793_ = lean_nat_dec_eq(v_b_791_, v___x_792_);
if (v___x_793_ == 0)
{
lean_object* v___x_794_; 
v___x_794_ = lean_nat_mod(v_a_790_, v_b_791_);
lean_dec(v_a_790_);
v_a_790_ = v_b_791_;
v_b_791_ = v___x_794_;
goto _start;
}
else
{
lean_dec(v_b_791_);
return v_a_790_;
}
}
}
LEAN_EXPORT lean_object* fv_num_decimalFrom(lean_object* v_s_796_, size_t v_i_797_, lean_object* v_acc_798_){
_start:
{
size_t v___x_799_; uint8_t v___x_800_; 
v___x_799_ = lean_sarray_size(v_s_796_);
v___x_800_ = lean_usize_dec_lt(v_i_797_, v___x_799_);
if (v___x_800_ == 0)
{
return v_acc_798_;
}
else
{
size_t v___x_801_; size_t v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; uint8_t v___x_805_; uint8_t v___x_806_; uint8_t v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; 
v___x_801_ = ((size_t)1ULL);
v___x_802_ = lean_usize_add(v_i_797_, v___x_801_);
v___x_803_ = lean_unsigned_to_nat(10u);
v___x_804_ = lean_nat_mul(v_acc_798_, v___x_803_);
lean_dec(v_acc_798_);
v___x_805_ = lean_byte_array_uget(v_s_796_, v_i_797_);
v___x_806_ = 48;
v___x_807_ = lean_uint8_sub(v___x_805_, v___x_806_);
v___x_808_ = lean_uint8_to_nat(v___x_807_);
v___x_809_ = lean_nat_add(v___x_804_, v___x_808_);
lean_dec(v___x_804_);
v_i_797_ = v___x_802_;
v_acc_798_ = v___x_809_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* fv_num_decimal(lean_object* v_s_816_){
_start:
{
lean_object* v___x_817_; size_t v___x_818_; lean_object* v___x_819_; 
v___x_817_ = lean_unsigned_to_nat(0u);
v___x_818_ = ((size_t)0ULL);
v___x_819_ = fv_num_decimalFrom(v_s_816_, v___x_818_, v___x_817_);
return v___x_819_;
}
}
LEAN_EXPORT lean_object* fv_num_iadd(uint8_t v_x_822_, lean_object* v_a_823_, uint8_t v_y_824_, lean_object* v_b_825_){
_start:
{
if (v_y_824_ == 0)
{
if (v_x_822_ == 0)
{
goto v___jp_832_;
}
else
{
goto v___jp_826_;
}
}
else
{
if (v_x_822_ == 0)
{
goto v___jp_826_;
}
else
{
goto v___jp_832_;
}
}
v___jp_826_:
{
uint8_t v___x_827_; 
v___x_827_ = lean_nat_dec_lt(v_a_823_, v_b_825_);
if (v___x_827_ == 0)
{
lean_object* v___x_828_; lean_object* v___x_829_; 
v___x_828_ = lean_nat_sub(v_a_823_, v_b_825_);
v___x_829_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_829_, 0, v___x_828_);
lean_ctor_set_uint8(v___x_829_, sizeof(void*)*1, v_x_822_);
return v___x_829_;
}
else
{
lean_object* v___x_830_; lean_object* v___x_831_; 
v___x_830_ = lean_nat_sub(v_b_825_, v_a_823_);
v___x_831_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_831_, 0, v___x_830_);
lean_ctor_set_uint8(v___x_831_, sizeof(void*)*1, v_y_824_);
return v___x_831_;
}
}
v___jp_832_:
{
lean_object* v___x_833_; lean_object* v___x_834_; 
v___x_833_ = lean_nat_add(v_a_823_, v_b_825_);
v___x_834_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_834_, 0, v___x_833_);
lean_ctor_set_uint8(v___x_834_, sizeof(void*)*1, v_x_822_);
return v___x_834_;
}
}
}
LEAN_EXPORT lean_object* fv_num_isub(uint8_t v_x_842_, lean_object* v_a_843_, uint8_t v_y_844_, lean_object* v_b_845_){
_start:
{
if (v_y_844_ == 0)
{
uint8_t v___x_846_; lean_object* v___x_847_; 
v___x_846_ = 1;
v___x_847_ = fv_num_iadd(v_x_842_, v_a_843_, v___x_846_, v_b_845_);
return v___x_847_;
}
else
{
uint8_t v___x_848_; lean_object* v___x_849_; 
v___x_848_ = 0;
v___x_849_ = fv_num_iadd(v_x_842_, v_a_843_, v___x_848_, v_b_845_);
return v___x_849_;
}
}
}
LEAN_EXPORT lean_object* fv_num_ineg(uint8_t v_x_857_, lean_object* v_a_858_){
_start:
{
if (v_x_857_ == 0)
{
uint8_t v___x_859_; lean_object* v___x_860_; 
v___x_859_ = 1;
v___x_860_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_860_, 0, v_a_858_);
lean_ctor_set_uint8(v___x_860_, sizeof(void*)*1, v___x_859_);
return v___x_860_;
}
else
{
uint8_t v___x_861_; lean_object* v___x_862_; 
v___x_861_ = 0;
v___x_862_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_862_, 0, v_a_858_);
lean_ctor_set_uint8(v___x_862_, sizeof(void*)*1, v___x_861_);
return v___x_862_;
}
}
}
LEAN_EXPORT lean_object* fv_num_imul(uint8_t v_x_867_, lean_object* v_a_868_, uint8_t v_y_869_, lean_object* v_b_870_){
_start:
{
lean_object* v___x_871_; 
v___x_871_ = lean_nat_mul(v_a_868_, v_b_870_);
if (v_y_869_ == 0)
{
if (v_x_867_ == 0)
{
goto v___jp_875_;
}
else
{
goto v___jp_872_;
}
}
else
{
if (v_x_867_ == 0)
{
goto v___jp_872_;
}
else
{
goto v___jp_875_;
}
}
v___jp_872_:
{
uint8_t v___x_873_; lean_object* v___x_874_; 
v___x_873_ = 1;
v___x_874_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_874_, 0, v___x_871_);
lean_ctor_set_uint8(v___x_874_, sizeof(void*)*1, v___x_873_);
return v___x_874_;
}
v___jp_875_:
{
uint8_t v___x_876_; lean_object* v___x_877_; 
v___x_876_ = 0;
v___x_877_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_877_, 0, v___x_871_);
lean_ctor_set_uint8(v___x_877_, sizeof(void*)*1, v___x_876_);
return v___x_877_;
}
}
}
LEAN_EXPORT lean_object* fv_num_itdiv(uint8_t v_x_885_, lean_object* v_a_886_, uint8_t v_y_887_, lean_object* v_b_888_){
_start:
{
lean_object* v___x_889_; 
v___x_889_ = lean_nat_div(v_a_886_, v_b_888_);
if (v_y_887_ == 0)
{
if (v_x_885_ == 0)
{
goto v___jp_893_;
}
else
{
goto v___jp_890_;
}
}
else
{
if (v_x_885_ == 0)
{
goto v___jp_890_;
}
else
{
goto v___jp_893_;
}
}
v___jp_890_:
{
uint8_t v___x_891_; lean_object* v___x_892_; 
v___x_891_ = 1;
v___x_892_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_892_, 0, v___x_889_);
lean_ctor_set_uint8(v___x_892_, sizeof(void*)*1, v___x_891_);
return v___x_892_;
}
v___jp_893_:
{
uint8_t v___x_894_; lean_object* v___x_895_; 
v___x_894_ = 0;
v___x_895_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_895_, 0, v___x_889_);
lean_ctor_set_uint8(v___x_895_, sizeof(void*)*1, v___x_894_);
return v___x_895_;
}
}
}
LEAN_EXPORT lean_object* fv_num_itmod(uint8_t v_x_903_, lean_object* v_a_904_, lean_object* v_b_905_){
_start:
{
lean_object* v___x_906_; lean_object* v___x_907_; 
v___x_906_ = lean_nat_mod(v_a_904_, v_b_905_);
v___x_907_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_907_, 0, v___x_906_);
lean_ctor_set_uint8(v___x_907_, sizeof(void*)*1, v_x_903_);
return v___x_907_;
}
}
LEAN_EXPORT lean_object* fv_num_iediv(uint8_t v_x_913_, lean_object* v_a_914_, uint8_t v_y_915_, lean_object* v_b_916_){
_start:
{
lean_object* v___y_918_; lean_object* v___y_922_; lean_object* v___y_926_; 
if (v_x_913_ == 0)
{
goto v___jp_927_;
}
else
{
lean_object* v___x_929_; uint8_t v___x_930_; 
v___x_929_ = lean_unsigned_to_nat(0u);
v___x_930_ = lean_nat_dec_eq(v_b_916_, v___x_929_);
if (v___x_930_ == 0)
{
lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; 
v___x_931_ = lean_nat_add(v_a_914_, v_b_916_);
v___x_932_ = lean_unsigned_to_nat(1u);
v___x_933_ = lean_nat_sub(v___x_931_, v___x_932_);
lean_dec(v___x_931_);
v___x_934_ = lean_nat_div(v___x_933_, v_b_916_);
lean_dec(v___x_933_);
v___y_926_ = v___x_934_;
goto v___jp_925_;
}
else
{
goto v___jp_927_;
}
}
v___jp_917_:
{
uint8_t v___x_919_; lean_object* v___x_920_; 
v___x_919_ = 1;
v___x_920_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_920_, 0, v___y_918_);
lean_ctor_set_uint8(v___x_920_, sizeof(void*)*1, v___x_919_);
return v___x_920_;
}
v___jp_921_:
{
uint8_t v___x_923_; lean_object* v___x_924_; 
v___x_923_ = 0;
v___x_924_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_924_, 0, v___y_922_);
lean_ctor_set_uint8(v___x_924_, sizeof(void*)*1, v___x_923_);
return v___x_924_;
}
v___jp_925_:
{
if (v_y_915_ == 0)
{
if (v_x_913_ == 0)
{
v___y_922_ = v___y_926_;
goto v___jp_921_;
}
else
{
v___y_918_ = v___y_926_;
goto v___jp_917_;
}
}
else
{
if (v_x_913_ == 0)
{
v___y_918_ = v___y_926_;
goto v___jp_917_;
}
else
{
v___y_922_ = v___y_926_;
goto v___jp_921_;
}
}
}
v___jp_927_:
{
lean_object* v___x_928_; 
v___x_928_ = lean_nat_div(v_a_914_, v_b_916_);
v___y_926_ = v___x_928_;
goto v___jp_925_;
}
}
}
LEAN_EXPORT lean_object* fv_num_iemod(uint8_t v_x_942_, lean_object* v_a_943_, lean_object* v_b_944_){
_start:
{
lean_object* v_r_945_; 
v_r_945_ = lean_nat_mod(v_a_943_, v_b_944_);
if (v_x_942_ == 0)
{
lean_object* v___x_946_; 
v___x_946_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_946_, 0, v_r_945_);
lean_ctor_set_uint8(v___x_946_, sizeof(void*)*1, v_x_942_);
return v___x_946_;
}
else
{
lean_object* v___x_947_; uint8_t v___x_948_; 
v___x_947_ = lean_unsigned_to_nat(0u);
v___x_948_ = lean_nat_dec_eq(v_b_944_, v___x_947_);
if (v___x_948_ == 0)
{
uint8_t v___x_949_; 
v___x_949_ = lean_nat_dec_eq(v_r_945_, v___x_947_);
if (v___x_949_ == 0)
{
lean_object* v___x_950_; lean_object* v___x_951_; 
v___x_950_ = lean_nat_sub(v_b_944_, v_r_945_);
lean_dec(v_r_945_);
v___x_951_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_951_, 0, v___x_950_);
lean_ctor_set_uint8(v___x_951_, sizeof(void*)*1, v___x_949_);
return v___x_951_;
}
else
{
lean_object* v___x_952_; 
v___x_952_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_952_, 0, v_r_945_);
lean_ctor_set_uint8(v___x_952_, sizeof(void*)*1, v___x_948_);
return v___x_952_;
}
}
else
{
lean_object* v___x_953_; 
v___x_953_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_953_, 0, v_r_945_);
lean_ctor_set_uint8(v___x_953_, sizeof(void*)*1, v___x_948_);
return v___x_953_;
}
}
}
}
LEAN_EXPORT uint8_t fv_num_icompare(uint8_t v_x_959_, lean_object* v_a_960_, uint8_t v_y_961_, lean_object* v_b_962_){
_start:
{
uint8_t v___x_976_; 
v___x_976_ = lean_nat_dec_eq(v_a_960_, v_b_962_);
if (v___x_976_ == 0)
{
goto v___jp_963_;
}
else
{
if (v_y_961_ == 0)
{
if (v_x_959_ == 0)
{
uint8_t v___x_977_; 
v___x_977_ = 1;
return v___x_977_;
}
else
{
goto v___jp_972_;
}
}
else
{
if (v_x_959_ == 0)
{
goto v___jp_972_;
}
else
{
uint8_t v___x_978_; 
v___x_978_ = 1;
return v___x_978_;
}
}
}
v___jp_963_:
{
if (v_x_959_ == 0)
{
if (v_y_961_ == 0)
{
uint8_t v___x_964_; 
v___x_964_ = lean_nat_dec_lt(v_b_962_, v_a_960_);
if (v___x_964_ == 0)
{
uint8_t v___x_965_; 
v___x_965_ = 0;
return v___x_965_;
}
else
{
uint8_t v___x_966_; 
v___x_966_ = 2;
return v___x_966_;
}
}
else
{
uint8_t v___x_967_; 
v___x_967_ = 2;
return v___x_967_;
}
}
else
{
if (v_y_961_ == 0)
{
uint8_t v___x_968_; 
v___x_968_ = 0;
return v___x_968_;
}
else
{
uint8_t v___x_969_; 
v___x_969_ = lean_nat_dec_lt(v_a_960_, v_b_962_);
if (v___x_969_ == 0)
{
uint8_t v___x_970_; 
v___x_970_ = 0;
return v___x_970_;
}
else
{
uint8_t v___x_971_; 
v___x_971_ = 2;
return v___x_971_;
}
}
}
}
v___jp_972_:
{
lean_object* v___x_973_; uint8_t v___x_974_; 
v___x_973_ = lean_unsigned_to_nat(0u);
v___x_974_ = lean_nat_dec_eq(v_a_960_, v___x_973_);
if (v___x_974_ == 0)
{
goto v___jp_963_;
}
else
{
uint8_t v___x_975_; 
v___x_975_ = 1;
return v___x_975_;
}
}
}
}
LEAN_EXPORT uint64_t fv_num_ilow(uint8_t v_x_987_, lean_object* v_d_988_){
_start:
{
if (v_x_987_ == 0)
{
uint64_t v___x_989_; 
v___x_989_ = fv_num_low(v_d_988_);
return v___x_989_;
}
else
{
uint64_t v___x_990_; uint64_t v___x_991_; uint64_t v___x_992_; 
v___x_990_ = 0ULL;
v___x_991_ = fv_num_low(v_d_988_);
v___x_992_ = lean_uint64_sub(v___x_990_, v___x_991_);
return v___x_992_;
}
}
}
#pragma pop_macro("LEAN_EXPORT")
#pragma GCC diagnostic pop
